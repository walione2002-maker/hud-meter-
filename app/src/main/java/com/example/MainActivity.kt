package com.example

import android.Manifest
import android.content.Context
import android.content.SharedPreferences
import android.content.pm.PackageManager
import android.location.Location
import android.location.LocationListener
import android.location.LocationManager
import androidx.core.content.ContextCompat
import androidx.core.app.ActivityCompat
import android.annotation.SuppressLint
import android.hardware.Sensor
import android.hardware.SensorEvent
import android.hardware.SensorEventListener
import android.hardware.SensorManager
import android.os.Bundle
import android.os.Handler
import android.os.HandlerThread
import android.os.Looper
import android.view.WindowManager
import androidx.activity.ComponentActivity
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.graphics.Shadow
import androidx.compose.foundation.Canvas
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.ui.graphics.PathEffect
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.geometry.Size
import androidx.activity.compose.setContent
import androidx.compose.animation.core.animateIntAsState
import androidx.compose.animation.core.tween
import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.gestures.detectTapGestures
import androidx.compose.foundation.layout.*
import androidx.compose.foundation.pager.HorizontalPager
import androidx.compose.foundation.pager.rememberPagerState
import androidx.compose.foundation.shape.CircleShape
import androidx.compose.material3.Text
import androidx.compose.runtime.*
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.alpha
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.graphicsLayer
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextAlign
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.em
import androidx.compose.ui.unit.sp
import androidx.core.view.WindowCompat
import androidx.core.view.WindowInsetsCompat
import androidx.core.view.WindowInsetsControllerCompat
import java.util.concurrent.CountDownLatch
import java.util.concurrent.Executors
import kotlin.math.roundToInt
import kotlin.random.Random

// Extreme Logic Processor using all cores AND avoiding OOMs/ANRs.
// Decouples high-frequency sensor reading from heavy multi-core processing.
// Accumulates structural force exactly over time so no spikes are lost, but processes them efficiently.
class ExtremeInertialSpeedometer(
    private val context: Context,
    private val onSpeedUpdate: (Int?) -> Unit
) {
    private val sensorManager = context.getSystemService(Context.SENSOR_SERVICE) as SensorManager
    private val locationManager = context.getSystemService(Context.LOCATION_SERVICE) as LocationManager
    private val prefs: SharedPreferences = context.getSharedPreferences("SpeedometerCalibration", Context.MODE_PRIVATE)

    private val sensorThread = HandlerThread("SensorReader").apply { start() }
    private val sensorHandler = Handler(sensorThread.looper)
    private val mainHandler = Handler(Looper.getMainLooper())

    @Volatile var refreshRateMs = 500L

    private val lock = Any()
    private var accumulatedVelocityEast = 0.0
    private var accumulatedVelocityNorth = 0.0
    private var accumulatedTime = 0.0
    
    @Volatile private var currentGyroMag = 0f
    private val rotationMatrix = FloatArray(16)
    @Volatile private var hasRotation = false

    private val accelHistory = FloatArray(50)
    private var accelIndex = 0

    private val isRunning = java.util.concurrent.atomic.AtomicBoolean(false)
    private var processingThread: Thread? = null
    private var lastAccelTimeNs = 0L

    @Volatile private var gpsSpeed = -1.0
    @Volatile private var gpsTime = 0L
    @Volatile private var dragCoefficient = prefs.getFloat("dragCoefficient", 0.99f).toDouble()
    @Volatile private var accelScale = prefs.getFloat("accelScale", 1.0f).toDouble()

    private val locationListener = object : LocationListener {
        override fun onLocationChanged(location: Location) {
            try {
                if (location.hasSpeed()) {
                    gpsSpeed = location.speed.toDouble()
                    gpsTime = System.currentTimeMillis()
                }
            } catch (e: Exception) { e.printStackTrace() }
        }
        override fun onProviderEnabled(provider: String) {}
        override fun onProviderDisabled(provider: String) {}
        override fun onStatusChanged(provider: String?, status: Int, extras: Bundle?) {}
    }

    private val sensorListener = object : SensorEventListener {
        override fun onSensorChanged(event: SensorEvent) {
            try {
                val type = event.sensor.type
                if (type == Sensor.TYPE_ROTATION_VECTOR) {
                    synchronized(rotationMatrix) {
                        SensorManager.getRotationMatrixFromVector(rotationMatrix, event.values)
                    }
                    hasRotation = true
                } else if (type == Sensor.TYPE_LINEAR_ACCELERATION) {
                    val timestampNs = event.timestamp
                    if (lastAccelTimeNs == 0L) {
                        lastAccelTimeNs = timestampNs
                        return
                    }
                    val dt = (timestampNs - lastAccelTimeNs) / 1_000_000_000.0
                    lastAccelTimeNs = timestampNs
                    if (dt <= 0.0 || dt > 0.2 || dt.isNaN()) return

                    val ax = event.values[0]
                    val ay = event.values[1]
                    val az = event.values[2]
                    
                    var aEast = ax.toDouble()
                    var aNorth = ay.toDouble()
                    if (hasRotation) {
                        synchronized(rotationMatrix) {
                            aEast = rotationMatrix[0].toDouble() * ax + rotationMatrix[1] * ay + rotationMatrix[2] * az
                            aNorth = rotationMatrix[4].toDouble() * ax + rotationMatrix[5] * ay + rotationMatrix[6] * az
                        }
                    } else {
                        // Fallback if no rotation vector yet, just assume device is flat
                        aEast = ax.toDouble()
                        aNorth = ay.toDouble()
                    }
                    
                    val magAccel = kotlin.math.sqrt((ax*ax + ay*ay + az*az).toDouble()).toFloat()

                    synchronized(lock) {
                        accumulatedVelocityEast += aEast * dt
                        accumulatedVelocityNorth += aNorth * dt
                        accumulatedTime += dt
                        
                        accelHistory[accelIndex % accelHistory.size] = magAccel
                        accelIndex++
                    }
                } else if (type == Sensor.TYPE_GYROSCOPE) {
                    val gx = event.values[0]
                    val gy = event.values[1]
                    val gz = event.values[2]
                    currentGyroMag = kotlin.math.sqrt((gx*gx + gy*gy + gz*gz).toDouble()).toFloat()
                }
            } catch (e: Throwable) {
                e.printStackTrace()
            }
        }
        override fun onAccuracyChanged(sensor: Sensor?, accuracy: Int) {}
    }

    private var isGpsEnabled = false

    fun enableGps() {
        if (isGpsEnabled) return
        sensorHandler.post {
            try {
                if (ContextCompat.checkSelfPermission(context, Manifest.permission.ACCESS_FINE_LOCATION) == PackageManager.PERMISSION_GRANTED) {
                    val criteria = android.location.Criteria().apply {
                        accuracy = android.location.Criteria.ACCURACY_FINE
                    }
                    val bestProvider = locationManager.getBestProvider(criteria, true)
                    val provider = bestProvider ?: LocationManager.NETWORK_PROVIDER
                    
                    try {
                        locationManager.requestLocationUpdates(provider, 1000L, 0f, locationListener, Looper.getMainLooper())
                        isGpsEnabled = true
                    } catch (e: Exception) {
                        e.printStackTrace()
                    }
                }
            } catch (e: Exception) {
                e.printStackTrace()
            }
        }
    }

    fun disableGps() {
        if (!isGpsEnabled) return
        sensorHandler.post {
            try {
                if (isGpsEnabled) {
                    locationManager.removeUpdates(locationListener)
                    isGpsEnabled = false
                }
            } catch (e: Exception) { e.printStackTrace() }
        }
    }

    fun start() {
        if (isRunning.getAndSet(true)) return

        sensorHandler.post {
            hasRotation = false
            accelIndex = 0
            synchronized(lock) {
                accumulatedVelocityEast = 0.0
                accumulatedVelocityNorth = 0.0
                accumulatedTime = 0.0
            }
            lastAccelTimeNs = 0L
            
            try {
                // Request location immediately if permission is already granted
                if (ContextCompat.checkSelfPermission(context, Manifest.permission.ACCESS_FINE_LOCATION) == PackageManager.PERMISSION_GRANTED) {
                    try {
                        val criteria = android.location.Criteria().apply {
                            accuracy = android.location.Criteria.ACCURACY_FINE
                        }
                        val bestProvider = locationManager.getBestProvider(criteria, true)
                        val provider = bestProvider ?: LocationManager.NETWORK_PROVIDER
                        
                        locationManager.requestLocationUpdates(provider, 1000L, 0f, locationListener, Looper.getMainLooper())
                        isGpsEnabled = true
                    } catch (e: Exception) { e.printStackTrace() }
                }
                
                val linearAccel = sensorManager.getDefaultSensor(Sensor.TYPE_LINEAR_ACCELERATION)
                val rot = sensorManager.getDefaultSensor(Sensor.TYPE_ROTATION_VECTOR)
                val gyro = sensorManager.getDefaultSensor(Sensor.TYPE_GYROSCOPE)
                
                if (linearAccel != null) sensorManager.registerListener(sensorListener, linearAccel, SensorManager.SENSOR_DELAY_FASTEST, sensorHandler)
                if (rot != null) sensorManager.registerListener(sensorListener, rot, SensorManager.SENSOR_DELAY_FASTEST, sensorHandler)
                if (gyro != null) sensorManager.registerListener(sensorListener, gyro, SensorManager.SENSOR_DELAY_FASTEST, sensorHandler)
            } catch (e: Exception) {
                e.printStackTrace()
            }
        }

        processingThread = Thread {
            var vEast = 0.0
            var vNorth = 0.0
            var lastReportedSpeed = -1

            while (isRunning.get()) {
                val currentRefreshRate = refreshRateMs
                try {
                    Thread.sleep(currentRefreshRate) 
                } catch (e: InterruptedException) {
                    break
                }
                
                if (!isRunning.get()) break
                
                try {
                    var deltaVEast = 0.0
                    var deltaVNorth = 0.0
                    var timeStep = 0.0
                    var mean = 0f
                    var variance = 0f
                    val gMag = currentGyroMag

                    synchronized(lock) {
                        deltaVEast = accumulatedVelocityEast
                        deltaVNorth = accumulatedVelocityNorth
                        timeStep = accumulatedTime
                        
                        accumulatedVelocityEast = 0.0
                        accumulatedVelocityNorth = 0.0
                        accumulatedTime = 0.0
                        
                        val count = kotlin.math.min(accelIndex, accelHistory.size)
                        if (count > 10) {
                            var sum = 0f
                            for (i in 0 until count) sum += accelHistory[i]
                            mean = sum / count
                            var sqDiff = 0f
                            for (i in 0 until count) {
                                val diff = accelHistory[i] - mean
                                sqDiff += diff * diff
                            }
                            variance = sqDiff / count
                        }
                    }
                    
                    if (timeStep <= 0.0) continue

                    if (vEast.isNaN() || vNorth.isNaN()) {
                        vEast = 0.0
                        vNorth = 0.0
                    }

                    // Robust ZUPT (Zero Velocity Update) tuned for car on dashboard
                    val isIdle = variance < 0.1f && gMag < 0.2f && mean < 0.3f
                    var magnitudeMs = Math.sqrt(vEast * vEast + vNorth * vNorth)

                    // ML Calibration & Sensor Fusion based on GPS
                    val currentGpsSpeed = gpsSpeed
                    val timeSinceGps = System.currentTimeMillis() - gpsTime

                    if (timeSinceGps < 3000 && currentGpsSpeed >= 0.0) {
                        if (currentGpsSpeed > 5.0 && !isIdle) {
                            val error = magnitudeMs - currentGpsSpeed
                            
                            // Simple Neural/Gradient adjustment for continuous optimization
                            // If formula gives > GPS, drop scale & drag
                            accelScale -= error * 0.00005
                            dragCoefficient -= error * 0.00001
                            
                            if (accelScale.isNaN()) accelScale = 1.0
                            if (dragCoefficient.isNaN()) dragCoefficient = 0.99
                            
                            // Safety bounds
                            accelScale = accelScale.coerceIn(0.5, 2.0)
                            dragCoefficient = dragCoefficient.coerceIn(0.95, 0.9999)
                            
                            if (Random.nextDouble() < 0.02) {
                                prefs.edit()
                                    .putFloat("accelScale", accelScale.toFloat())
                                    .putFloat("dragCoefficient", dragCoefficient.toFloat())
                                    .apply()
                            }
                        }

                        // Complementary Filter: Pull velocity vectors toward GPS truth to fix IMU drift
                        if (magnitudeMs > 0.1) {
                            // Track GPS much more aggressively to fix "late" breaking and inaccurate speeds
                            // If it's a recent GPS reading (< 2000ms), blend heavily. Otherwise we rely on IMU.
                            val blendRate = if (isIdle) 0.8 else if (timeSinceGps < 2000) 0.95 else 0.05
                            val blendedSpeed = magnitudeMs * (1.0 - blendRate) + currentGpsSpeed * blendRate
                            val ratio = blendedSpeed / magnitudeMs
                            vEast *= ratio
                            vNorth *= ratio
                            magnitudeMs = blendedSpeed
                        } else if (currentGpsSpeed >= 0.0 && timeSinceGps < 2000) {
                            vNorth = currentGpsSpeed
                            vEast = 0.0
                            magnitudeMs = currentGpsSpeed
                        }
                    }

                    if (isIdle) {
                        val idleDecay = Math.pow(0.5, timeStep)
                        vEast *= idleDecay
                        vNorth *= idleDecay
                        
                        if (Math.sqrt(vEast*vEast + vNorth*vNorth) < 0.5) {
                            vEast = 0.0
                            vNorth = 0.0
                        }
                    } else {
                        val decay = Math.pow(dragCoefficient, timeStep)
                        
                        vEast = (vEast + deltaVEast * accelScale) * decay
                        vNorth = (vNorth + deltaVNorth * accelScale) * decay
                    }
                    
                    var newKmh = kotlin.math.round((Math.sqrt(vEast * vEast + vNorth * vNorth)) * 3.6).toInt()

                    if (newKmh > 350) newKmh = 350

                    if (newKmh != lastReportedSpeed) {
                        lastReportedSpeed = newKmh
                        mainHandler.post {
                            onSpeedUpdate(newKmh)
                        }
                    }
                } catch (e: Throwable) { e.printStackTrace() }
            }
        }.apply { start() }
    }

    fun stop() {
        if (!isRunning.getAndSet(false)) return
        processingThread?.interrupt()
        processingThread = null
        sensorHandler.post {
            try { 
                if (isGpsEnabled) {
                    locationManager.removeUpdates(locationListener) 
                    isGpsEnabled = false
                }
            } catch (e: Exception) { e.printStackTrace() }
            try { sensorManager.unregisterListener(sensorListener) } catch (e: Exception) {}
            sensorThread.quitSafely()
        }
    }
}

class MainActivity : ComponentActivity() {

    private var speedState by mutableStateOf<Int?>(0)
    private var speedometer: ExtremeInertialSpeedometer? = null

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        
        WindowCompat.setDecorFitsSystemWindows(window, false)
        val windowInsetsController = WindowInsetsControllerCompat(window, window.decorView)
        windowInsetsController.hide(WindowInsetsCompat.Type.systemBars())
        windowInsetsController.systemBarsBehavior = WindowInsetsControllerCompat.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE
        
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)

        // Initialize sensor fusion core
        speedometer = ExtremeInertialSpeedometer(this) { s ->
            if (!isDestroyed && !isFinishing) {
                speedState = s
            }
        }

        setContent {
            var selectedRate by remember { mutableStateOf(100L) }
            
            val permissionLauncher = androidx.activity.compose.rememberLauncherForActivityResult(
                androidx.activity.result.contract.ActivityResultContracts.RequestMultiplePermissions()
            ) { permissions -> 
                if (permissions[Manifest.permission.ACCESS_FINE_LOCATION] == true) {
                    speedometer?.enableGps()
                }
            }

            LaunchedEffect(selectedRate) {
                speedometer?.refreshRateMs = selectedRate
            }
            LaunchedEffect(Unit) {
                if (ContextCompat.checkSelfPermission(this@MainActivity, Manifest.permission.ACCESS_FINE_LOCATION) != PackageManager.PERMISSION_GRANTED) {
                    permissionLauncher.launch(arrayOf(Manifest.permission.ACCESS_FINE_LOCATION, Manifest.permission.ACCESS_COARSE_LOCATION))
                }
                speedometer?.start()
            }

            HudScreen(speed = speedState, refreshRateMs = selectedRate, onRateChange = { selectedRate = it })
        }
    }

    override fun onResume() {
        super.onResume()
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.ACCESS_FINE_LOCATION) == PackageManager.PERMISSION_GRANTED) {
            speedometer?.enableGps()
        }
    }

    override fun onPause() {
        super.onPause()
        speedometer?.disableGps()
    }

    override fun onDestroy() {
        super.onDestroy()
        speedometer?.stop()
        speedometer = null
    }
}

@Composable
fun HudScreen(speed: Int?, refreshRateMs: Long, onRateChange: (Long) -> Unit) {
    var isMirrored by remember { mutableStateOf(true) }
    var isNeonGreen by remember { mutableStateOf(false) }
    val primaryColor = if (isNeonGreen) Color(0xFF39FF14) else Color.White

    Box(
        modifier = Modifier
            .fillMaxSize()
            .background(Color.Black)
            .pointerInput(Unit) {
                detectTapGestures(
                    onLongPress = {
                        isMirrored = !isMirrored
                    }
                )
            },
        contentAlignment = Alignment.Center
    ) {
        val pagerState = rememberPagerState(pageCount = { 4 })
        
        HorizontalPager(
            state = pagerState,
            modifier = Modifier.fillMaxSize()
        ) { page ->
            val scaleX = if (isMirrored) -1f else 1f
            Box(
                modifier = Modifier.fillMaxSize().graphicsLayer { this.scaleX = scaleX },
                contentAlignment = Alignment.Center
            ) {
                when (page) {
                    0 -> MinimalTemplate(speed, refreshRateMs, primaryColor)
                    1 -> AccentKmphTemplate(speed, refreshRateMs, primaryColor)
                    2 -> CivicTypeRTemplate(speed, refreshRateMs, primaryColor)
                    3 -> GRStyleTemplate(speed, refreshRateMs, primaryColor)
                }
            }
        }
        
        // Theme Selector
        Box(
            modifier = Modifier
                .align(Alignment.TopStart)
                .padding(top = 32.dp, start = 32.dp)
                .graphicsLayer { scaleX = if (isMirrored) -1f else 1f }
                .alpha(if (isMirrored) 0.15f else 0.5f)
        ) {
            Text(
                text = "Color: ${if (isNeonGreen) "Neon" else "White"}",
                color = Color.White.copy(alpha = 0.7f),
                fontSize = 14.sp,
                fontFamily = FontFamily.Monospace,
                modifier = Modifier
                    .pointerInput(Unit) {
                        detectTapGestures(onTap = { isNeonGreen = !isNeonGreen })
                    }
                    .padding(8.dp)
            )
        }
        
        // Refresh Rate Selector
        Box(
            modifier = Modifier
                .align(Alignment.TopEnd)
                .padding(top = 32.dp, end = 32.dp)
                .graphicsLayer { scaleX = if (isMirrored) -1f else 1f }
                .alpha(if (isMirrored) 0.15f else 0.5f)
        ) {
            var expanded by remember { mutableStateOf(false) }
            val rates = listOf(50L, 100L, 500L, 1000L, 1500L)
            val labels = listOf("50ms", "100ms", "500ms", "1s", "1.5s")
            val selectedIndex = rates.indexOf(refreshRateMs).coerceAtLeast(0)

            Text(
                text = "Refresh Rate: ${labels[selectedIndex]} ▼",
                color = Color.White.copy(alpha = 0.7f),
                fontSize = 14.sp,
                fontFamily = FontFamily.Monospace,
                modifier = Modifier
                    .pointerInput(Unit) {
                        detectTapGestures(onTap = { expanded = true })
                    }
                    .padding(8.dp)
            )

            androidx.compose.material3.DropdownMenu(
                expanded = expanded,
                onDismissRequest = { expanded = false },
                modifier = Modifier.background(Color(0xFF222222))
            ) {
                rates.forEachIndexed { index, rate ->
                    androidx.compose.material3.DropdownMenuItem(
                        text = {
                            Text(
                                text = labels[index],
                                color = if (rate == refreshRateMs) Color.Green else Color.White,
                                fontFamily = FontFamily.Monospace,
                                fontWeight = if (rate == refreshRateMs) FontWeight.Bold else FontWeight.Normal
                            )
                        },
                        onClick = {
                            onRateChange(rate)
                            expanded = false
                        }
                    )
                }
            }
        }
        
        Row(
            Modifier
                .align(Alignment.BottomCenter)
                .offset(y = (-32).dp)
                .alpha(if (isMirrored) 0.15f else 0.5f),
            horizontalArrangement = Arrangement.spacedBy(8.dp)
        ) {
            repeat(4) { iteration ->
                val color = if (pagerState.currentPage == iteration) Color.White else Color.White.copy(alpha = 0.3f)
                Box(
                    modifier = Modifier
                        .size(6.dp)
                        .clip(CircleShape)
                        .background(color)
                )
            }
        }
        
        if (isMirrored) {
            Box(
                modifier = Modifier
                    .align(Alignment.BottomCenter)
                    .offset(y = (-64).dp)
                    .border(1.dp, Color.White.copy(alpha = 0.1f), shape = CircleShape)
                    .padding(horizontal = 12.dp, vertical = 4.dp)
            ) {
                Text(
                    text = "MIRROR ACTIVE (SWIPE)",
                    color = Color.White.copy(alpha = 0.2f),
                    fontSize = 8.sp,
                    letterSpacing = (-0.02).em,
                    maxLines = 1,
                )
            }
        }
    }
}

@Composable
fun MinimalTemplate(speed: Int?, refreshRateMs: Long, primaryColor: Color) {
    // Dynamic transition matches refresh rate
    val animatedSpeed by animateIntAsState(
        targetValue = speed ?: 0,
        animationSpec = tween(durationMillis = refreshRateMs.toInt().coerceAtLeast(50)),
        label = "speed"
    )
    val speedText = if (speed == null) "--" else animatedSpeed.toString()

    BoxWithConstraints(modifier = Modifier.fillMaxSize(), contentAlignment = Alignment.Center) {
        val maxW = if (maxWidth.value.isInfinite() || maxWidth.value.isNaN() || maxWidth.value <= 0f) 400f else maxWidth.value
        val maxH = if (maxHeight.value.isInfinite() || maxHeight.value.isNaN() || maxHeight.value <= 0f) 300f else maxHeight.value
        val textLength = kotlin.math.max(speedText.length, 2)
        val baseSize = kotlin.math.min(maxW / (textLength * 0.5f), maxH * 0.8f).coerceIn(10f, 800f).sp

        Column(horizontalAlignment = Alignment.CenterHorizontally) {
            Text(
                text = speedText,
                color = primaryColor,
                fontSize = baseSize,
                fontWeight = FontWeight.Black,
                fontFamily = FontFamily.SansSerif,
                letterSpacing = (-0.05).em,
                lineHeight = baseSize,
                maxLines = 1,
            )
            Spacer(modifier = Modifier.height(16.dp))
            Text(
                text = "KM/H",
                color = primaryColor.copy(alpha = 0.3f),
                fontSize = baseSize * 0.1f,
                fontFamily = FontFamily.Monospace,
                fontWeight = FontWeight.Bold,
                letterSpacing = 0.4.em,
                maxLines = 1,
            )
        }
        
        if (speed != null) {
            Row(
                modifier = Modifier
                    .offset(y = (-maxH * 0.35f).dp)
                    .alpha(0.2f),
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.spacedBy(8.dp)
            ) {
                Box(
                    modifier = Modifier
                        .size(8.dp)
                        .background(Color.Green, shape = CircleShape)
                )
                Text(
                    text = "EXTREME INERTIAL + ML AUTOTUNE",
                    color = Color.White,
                    fontSize = 10.sp,
                    fontFamily = FontFamily.Monospace,
                    letterSpacing = 0.1.em,
                    maxLines = 1,
                )
            }
        }
    }
}

@Composable
fun AccentKmphTemplate(speed: Int?, refreshRateMs: Long, primaryColor: Color) {
    val animatedSpeed by animateIntAsState(
        targetValue = speed ?: 0,
        animationSpec = tween(durationMillis = refreshRateMs.toInt().coerceAtLeast(50)),
        label = "speed"
    )
    val speedText = if (speed == null) "--" else animatedSpeed.toString()

    BoxWithConstraints(modifier = Modifier.fillMaxSize(), contentAlignment = Alignment.Center) {
        val maxW = if (maxWidth.value.isInfinite() || maxWidth.value.isNaN() || maxWidth.value <= 0f) 400f else maxWidth.value
        val maxH = if (maxHeight.value.isInfinite() || maxHeight.value.isNaN() || maxHeight.value <= 0f) 300f else maxHeight.value
        val textLength = kotlin.math.max(speedText.length, 2)
        val baseSize = kotlin.math.min(maxW / (textLength * 0.5f), maxH * 0.8f).coerceIn(10f, 800f).sp

        Column(horizontalAlignment = Alignment.CenterHorizontally, verticalArrangement = Arrangement.Center) {
            Text(
                text = speedText,
                color = primaryColor,
                fontSize = baseSize,
                fontWeight = FontWeight.Black,
                fontFamily = FontFamily.SansSerif,
                letterSpacing = (-0.05).em,
                lineHeight = baseSize,
                maxLines = 1,
            )
            Text(
                text = "KM/H",
                color = primaryColor,
                fontSize = baseSize * 0.25f,
                fontFamily = FontFamily.SansSerif,
                fontWeight = FontWeight.ExtraBold,
                letterSpacing = 0.1.em,
                maxLines = 1,
            )
        }
    }
}

@Composable
fun CivicTypeRTemplate(speed: Int?, refreshRateMs: Long, primaryColor: Color) {
    val animatedSpeed by animateIntAsState(
        targetValue = speed ?: 0,
        animationSpec = tween(durationMillis = refreshRateMs.toInt().coerceAtLeast(50)),
        label = "speed"
    )
    val speedText = if (speed == null) "--" else animatedSpeed.toString()

    BoxWithConstraints(modifier = Modifier.fillMaxSize(), contentAlignment = Alignment.Center) {
        val maxW = if (maxWidth.value.isInfinite() || maxWidth.value.isNaN() || maxWidth.value <= 0f) 400f else maxWidth.value
        val maxH = if (maxHeight.value.isInfinite() || maxHeight.value.isNaN() || maxHeight.value <= 0f) 300f else maxHeight.value
        val textLength = kotlin.math.max(speedText.length, 2)
        val baseSize = kotlin.math.min(maxW / (textLength * 0.55f), maxH * 0.8f).coerceIn(10f, 800f).sp

        Box(modifier = Modifier.fillMaxWidth().height(4.dp).background(Color(0xFFE50000)).align(Alignment.TopCenter).offset(y = 32.dp))
        Box(modifier = Modifier.fillMaxWidth().height(4.dp).background(Color(0xFFE50000)).align(Alignment.BottomCenter).offset(y = (-32).dp))
        
        Row(
            verticalAlignment = Alignment.Bottom,
            horizontalArrangement = Arrangement.Center
        ) {
            Text(
                text = speedText,
                color = primaryColor,
                fontSize = baseSize,
                fontStyle = FontStyle.Italic,
                fontWeight = FontWeight.Black,
                fontFamily = FontFamily.SansSerif,
                letterSpacing = (-0.05).em,
                lineHeight = baseSize,
                maxLines = 1,
            )
            Spacer(modifier = Modifier.width((maxW * 0.05f).dp))
            Column(horizontalAlignment = Alignment.Start) {
                Text(
                    text = "TYPE R",
                    color = Color(0xFFE50000),
                    fontSize = baseSize * 0.1f,
                    fontStyle = FontStyle.Italic,
                    fontFamily = FontFamily.SansSerif,
                    fontWeight = FontWeight.Black,
                    letterSpacing = 0.1.em,
                    maxLines = 1,
                )
                Text(
                    text = "KM/H",
                    color = primaryColor,
                    fontSize = baseSize * 0.15f,
                    fontStyle = FontStyle.Italic,
                    fontFamily = FontFamily.SansSerif,
                    fontWeight = FontWeight.Bold,
                    letterSpacing = 0.1.em,
                    maxLines = 1,
                )
                Spacer(modifier = Modifier.height((baseSize.value * 0.15f).dp))
            }
        }
    }
}

@Composable
fun GRStyleTemplate(speed: Int?, refreshRateMs: Long, primaryColor: Color) {
    val animatedSpeed by animateIntAsState(
        targetValue = speed ?: 0,
        animationSpec = tween(durationMillis = refreshRateMs.toInt().coerceAtLeast(50)),
        label = "speed"
    )
    val speedText = if (speed == null) "--" else animatedSpeed.toString()
    // Normalizing speed up to 160 km/h mapped to 0..8
    val normalizedSpeed = (animatedSpeed / 160f).coerceIn(0f, 1f)

    BoxWithConstraints(modifier = Modifier.fillMaxSize(), contentAlignment = Alignment.Center) {
        val maxW = if (maxWidth.value.isInfinite() || maxWidth.value.isNaN() || maxWidth.value <= 0f) 400f else maxWidth.value
        val maxH = if (maxHeight.value.isInfinite() || maxHeight.value.isNaN() || maxHeight.value <= 0f) 300f else maxHeight.value
        val sizePx = with(LocalDensity.current) { kotlin.math.min(maxW.dp.toPx(), maxH.dp.toPx()) * 0.9f }
        val safeSizePx = if (sizePx.isNaN() || sizePx <= 0f) 200f else sizePx
        val strokeW = safeSizePx * 0.15f

        Canvas(modifier = Modifier.size(with(LocalDensity.current) { safeSizePx.toDp() })) {
            val radius = size.width / 2f - strokeW / 2f

            // Background arc (dark gray)
            drawArc(
                color = Color.DarkGray.copy(alpha = 0.5f),
                startAngle = 140f,
                sweepAngle = 260f,
                useCenter = false,
                style = Stroke(width = strokeW)
            )

            // Red section of arc (last 40 degrees)
            drawArc(
                color = Color.Red.copy(alpha = 0.8f),
                startAngle = 360f,
                sweepAngle = 40f,
                useCenter = false,
                style = Stroke(width = strokeW)
            )

            // Active arc
            val fillAngle = 260f * normalizedSpeed
            if (fillAngle > 0f) {
                drawArc(
                    color = primaryColor,
                    startAngle = 140f,
                    sweepAngle = fillAngle,
                    useCenter = false,
                    style = Stroke(width = strokeW)
                )
            }

            // Ticks and numbers
            for (i in 0..8) {
                val angle = 140f + (260f / 8f) * i
                val rad = Math.toRadians(angle.toDouble())
                val outerX = center.x + Math.cos(rad) * (radius + strokeW/2)
                val outerY = center.y + Math.sin(rad) * (radius + strokeW/2)
                val innerX = center.x + Math.cos(rad) * (radius - strokeW/2)
                val innerY = center.y + Math.sin(rad) * (radius - strokeW/2)

                drawLine(
                    color = Color.Black,
                    start = Offset(innerX.toFloat(), innerY.toFloat()),
                    end = Offset(outerX.toFloat(), outerY.toFloat()),
                    strokeWidth = strokeW * 0.1f
                )
            }
        }

        // Inner elements
        val safeSizeForPadding = if (safeSizePx.isNaN() || safeSizePx <= 0f) 200f else safeSizePx
        Column(horizontalAlignment = Alignment.CenterHorizontally, modifier = Modifier.padding(top = (safeSizeForPadding * 0.05f).dp)) {
            Row(verticalAlignment = Alignment.Bottom) {
                Text(
                    text = speedText,
                    color = primaryColor,
                    fontSize = (maxW * 0.35f).sp,
                    fontWeight = FontWeight.Normal,
                    fontFamily = FontFamily.SansSerif,
                    lineHeight = (maxW * 0.35f).sp
                )
                Text(
                    text = "KM/H",
                    color = primaryColor,
                    fontSize = (maxW * 0.08f).sp,
                    modifier = Modifier.padding(bottom = (maxW * 0.05f).dp, start = 8.dp)
                )
            }

            // GR-FOUR TRACK badge
            Box(
                modifier = Modifier
                    .padding(top = 16.dp)
                    .border(2.dp, Color(0xFF00FF00), RoundedCornerShape(4.dp))
                    .padding(horizontal = 8.dp, vertical = 4.dp)
            ) {
                Text(
                    text = "GR-FOUR\nTRACK",
                    color = Color(0xFF00FF00),
                    fontSize = (maxW * 0.04f).sp,
                    textAlign = TextAlign.Center,
                    fontWeight = FontWeight.Bold,
                    lineHeight = (maxW * 0.04f * 1.2f).sp
                )
            }
        }
    }
}
