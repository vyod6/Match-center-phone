package com.matchsync.uvc

import android.Manifest
import android.app.Notification
import android.app.NotificationChannel
import android.app.NotificationManager
import android.app.PendingIntent
import android.app.PictureInPictureParams
import android.content.BroadcastReceiver
import android.content.ClipboardManager
import android.content.Context
import android.content.Intent
import android.content.IntentFilter
import android.content.pm.ActivityInfo
import android.content.pm.PackageManager
import android.content.res.Configuration
import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.ImageFormat
import android.graphics.Paint
import android.graphics.Rect
import android.graphics.RectF
import android.graphics.Typeface
import android.graphics.YuvImage
import android.graphics.drawable.GradientDrawable
import android.graphics.drawable.Icon
import android.hardware.usb.UsbDevice
import android.hardware.usb.UsbManager
import android.media.AudioAttributes as AndroidAudioAttributes
import android.media.AudioFocusRequest
import android.media.AudioManager
import android.media.MediaMetadata
import android.media.session.MediaSession
import android.media.session.PlaybackState
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.text.TextUtils
import android.util.Log
import android.util.Rational
import android.view.Gravity
import android.view.SurfaceHolder
import android.view.View
import android.view.ViewGroup
import android.widget.AdapterView
import android.widget.ArrayAdapter
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.SeekBar
import android.widget.TextView
import android.widget.Toast
import androidx.activity.result.contract.ActivityResultContracts
import androidx.annotation.OptIn
import androidx.appcompat.app.AlertDialog
import androidx.appcompat.app.AppCompatActivity
import androidx.core.content.ContextCompat
import androidx.core.view.WindowCompat
import androidx.core.view.WindowInsetsCompat
import androidx.core.view.WindowInsetsControllerCompat
import androidx.media3.common.AudioAttributes
import androidx.media3.common.C
import androidx.media3.common.MediaItem
import androidx.media3.common.PlaybackException
import androidx.media3.common.Player
import androidx.media3.common.util.UnstableApi
import androidx.media3.datasource.DefaultDataSource
import androidx.media3.datasource.DefaultHttpDataSource
import androidx.media3.exoplayer.ExoPlayer
import androidx.media3.exoplayer.source.DefaultMediaSourceFactory
import com.herohan.uvcapp.CameraHelper
import com.herohan.uvcapp.ICameraHelper
import com.matchsync.uvc.databinding.ActivityMainBinding
import com.serenegiant.usb.IFrameCallback
import com.serenegiant.usb.Size
import com.serenegiant.usb.UVCCamera
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.cancel
import kotlinx.coroutines.launch
import kotlinx.coroutines.withContext
import org.json.JSONArray
import org.json.JSONObject
import java.io.ByteArrayOutputStream
import java.net.HttpURLConnection
import java.net.URL
import java.nio.ByteBuffer
import java.util.Locale
import java.util.concurrent.Executors
import java.util.concurrent.RejectedExecutionException
import java.util.concurrent.atomic.AtomicBoolean
import kotlin.math.abs

class MainActivity : AppCompatActivity() {

    private lateinit var binding: ActivityMainBinding

    private val mainHandler = Handler(Looper.getMainLooper())
    private val ioScope = CoroutineScope(SupervisorJob() + Dispatchers.Main.immediate)

    private val frameEncoderExecutor = Executors.newSingleThreadExecutor()
    private val isEncodingFrame = AtomicBoolean(false)

    private var cameraHelper: ICameraHelper? = null
    private var isSurfaceReady = false
    private var isCameraOpened = false
    private var isFrameCallbackAttached = false
    private var prefer60Fps = false
    private var activeVideoWidth = 1920
    private var activeVideoHeight = 1080
    private var activeVideoFps = 30

    // Single guarded NV21 buffer + reusable JPEG output stream to avoid per-frame GC stalls
    private var reusableNv21Buffer = ByteArray(0)
    private val jpegOutputStream = ByteArrayOutputStream(384 * 1024)

    private val ringBuffer = MjpegRingBuffer(
        maxMemoryBytes = MAX_RING_BUFFER_BYTES
    )

    @Volatile
    private var isBufferingActive: Boolean = false

    @Volatile
    private var timeshiftOffsetMs: Long = 0L

    @Volatile
    private var isVideoPaused: Boolean = false

    @Volatile
    private var pausedTargetTimestampMs: Long = 0L

    @Volatile
    private var hasPausedFrameRendered: Boolean = false

    private var isUserScrubbingTimeshift = false
    private var reusableDecodeBitmap: Bitmap? = null
    private val decodeExecutor = Executors.newSingleThreadExecutor()
    private val isDecodingDisplayFrame = AtomicBoolean(false)

    private var exoPlayer: ExoPlayer? = null
    private var currentAudioUrl: String = ""
    private var currentChannelName: String = ""
    private var currentMatchTitle: String = ""
    private var currentVolumePercent: Int = 100
    private var isAudioManuallyPaused: Boolean = false
    private var audioRetryCount: Int = 0
    private var isAudioPanelVisible = false

    private lateinit var audioManager: AudioManager
    private var audioFocusRequest: AudioFocusRequest? = null
    private var isDuckedByFocus = false
    private var isPausedByTransientFocusLoss = false

    private lateinit var notificationManager: NotificationManager
    private var mediaSession: MediaSession? = null
    private var hasRequestedNotificationPerm = false

    private val quickSlots = Array(3) { idx ->
        QuickMatchSlot("Match ${idx + 1}", "", "")
    }
    private var activeSlotIndex = 0
    private val slotSessionDelayMs = mutableMapOf<String, Long>()

    private val presets = mutableListOf<AudioPreset>()
    private lateinit var presetsAdapter: ArrayAdapter<String>
    private var suppressPresetSpinnerCallback = false

    private val m3uChannels = mutableListOf<M3uChannel>()
    private lateinit var channelsAdapter: ArrayAdapter<String>
    private var suppressChannelSpinnerCallback = false

    private var overlayVisible = true

    private val prefs by lazy {
        getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE)
    }

    private val requestCameraPermissionLauncher = registerForActivityResult(
        ActivityResultContracts.RequestPermission()
    ) { granted ->
        if (granted) {
            scanAndSelectExistingUsbDevice()
        } else {
            binding.tvVideoStatus.visibility = View.VISIBLE
            binding.tvVideoStatus.text =
                "Camera permission needed for USB capture.\nTap here for Matches & 3-Slot Switcher"
        }
    }

    private val requestNotificationPermissionLauncher = registerForActivityResult(
        ActivityResultContracts.RequestPermission()
    ) { granted ->
        if (granted) {
            updateMediaNotification()
        }
    }

    private val openM3uDocumentLauncher = registerForActivityResult(
        ActivityResultContracts.OpenDocument()
    ) { uri: Uri? ->
        if (uri != null) {
            loadM3uFromUri(uri)
        }
    }

    private val notificationActionReceiver = object : BroadcastReceiver() {
        override fun onReceive(context: Context?, intent: Intent?) {
            if (intent?.action == ACTION_NOTIFICATION_TOGGLE_AUDIO) {
                toggleAudioPlayPause()
            }
        }
    }

    private val audioFocusChangeListener = AudioManager.OnAudioFocusChangeListener { focusChange ->
        when (focusChange) {
            AudioManager.AUDIOFOCUS_LOSS_TRANSIENT_CAN_DUCK -> {
                isDuckedByFocus = true
                exoPlayer?.volume = (currentVolumePercent / 100f) * 0.20f
            }

            AudioManager.AUDIOFOCUS_LOSS_TRANSIENT -> {
                val player = exoPlayer
                if (player != null && !isAudioManuallyPaused &&
                    (player.isPlaying || player.playWhenReady)
                ) {
                    isPausedByTransientFocusLoss = true
                    player.pause()
                    updateAudioStatusUi()
                    updateMediaNotification()
                }
            }

            AudioManager.AUDIOFOCUS_GAIN -> {
                if (isDuckedByFocus) {
                    isDuckedByFocus = false
                    exoPlayer?.volume = currentVolumePercent / 100f
                }
                if (isPausedByTransientFocusLoss) {
                    isPausedByTransientFocusLoss = false
                    if (!isAudioManuallyPaused && currentAudioUrl.isNotBlank()) {
                        val player = exoPlayer
                        if (player != null && player.playbackState == Player.STATE_READY &&
                            player.playerError == null
                        ) {
                            player.seekToDefaultPosition()
                            player.play()
                            updateAudioStatusUi()
                            updateMediaNotification()
                        } else {
                            connectAudioStream(
                                currentAudioUrl,
                                autoPlay = true,
                                channelName = currentChannelName,
                                matchTitle = currentMatchTitle
                            )
                        }
                    }
                }
            }

            AudioManager.AUDIOFOCUS_LOSS -> {
                isDuckedByFocus = false
                isPausedByTransientFocusLoss = false
                exoPlayer?.pause()
                updateAudioStatusUi()
                updateMediaNotification()
            }
        }
    }

    private val hideOverlayRunnable = Runnable {
        if (!isAudioPanelVisible && !isInPictureInPictureMode && isCameraOpened) {
            setOverlayVisible(false)
        }
    }

    private val audioRetryRunnable = Runnable {
        if (!isFinishing && !isDestroyed &&
            currentAudioUrl.isNotBlank() &&
            !isAudioManuallyPaused
        ) {
            connectAudioStream(
                currentAudioUrl,
                autoPlay = true,
                channelName = currentChannelName,
                matchTitle = currentMatchTitle
            )
        }
    }

    private val timeshiftLoopRunnable = object : Runnable {
        override fun run() {
            if (!isFinishing && !isDestroyed) {
                if (isVideoPaused) {
                    updateDynamicBufferWindow()
                }
                updateTelemetryUi()
                if (isBufferingActive) {
                    if (isVideoPaused && !hasPausedFrameRendered) {
                        renderTimeshiftFrameAt(pausedTargetTimestampMs)
                    } else if (!isLiveMode() && !isVideoPaused) {
                        val targetTs = System.currentTimeMillis() - timeshiftOffsetMs
                        renderTimeshiftFrameAt(targetTs)
                    }
                }
                mainHandler.postDelayed(this, TIMESHIFT_RENDER_INTERVAL_MS)
            }
        }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        binding = ActivityMainBinding.inflate(layoutInflater)
        setContentView(binding.root)

        requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_PORTRAIT

        audioManager = getSystemService(Context.AUDIO_SERVICE) as AudioManager
        notificationManager = getSystemService(Context.NOTIFICATION_SERVICE) as NotificationManager

        configureFullscreen()
        initMediaSessionAndNotifications()
        initAudioPlayer()
        initUiControls()
        loadSavedSettingsAndPresets()
        initUvcCamera()

        ensureCameraPermissionAndScan()
        mainHandler.post(timeshiftLoopRunnable)
        scheduleOverlayAutoHide()
    }

    override fun onNewIntent(intent: Intent) {
        super.onNewIntent(intent)
        setIntent(intent)
        if (intent.action == UsbManager.ACTION_USB_DEVICE_ATTACHED) {
            ensureCameraPermissionAndScan()
        }
    }

    override fun onStart() {
        super.onStart()
        if (exoPlayer == null) {
            initAudioPlayer()
        }
    }

    override fun onResume() {
        super.onResume()
        val player = exoPlayer
        if (player != null &&
            currentAudioUrl.isNotBlank() &&
            !isAudioManuallyPaused &&
            !isPausedByTransientFocusLoss &&
            (player.playbackState == Player.STATE_IDLE ||
                player.playbackState == Player.STATE_ENDED ||
                player.playerError != null)
        ) {
            audioRetryCount = 0
            connectAudioStream(
                currentAudioUrl,
                autoPlay = true,
                channelName = currentChannelName,
                matchTitle = currentMatchTitle
            )
        }
    }

    override fun onStop() {
        super.onStop()
        if (!isInPictureInPictureMode && isFinishing) {
            releaseAllResources()
        }
    }

    override fun onUserLeaveHint() {
        super.onUserLeaveHint()
        if (isCameraOpened && !isFinishing && !isDestroyed) {
            enterPipModeIfSupported()
        }
    }

    override fun onPictureInPictureModeChanged(
        isInPictureInPictureMode: Boolean,
        newConfig: Configuration
    ) {
        super.onPictureInPictureModeChanged(isInPictureInPictureMode, newConfig)
        if (isInPictureInPictureMode) {
            mainHandler.removeCallbacks(hideOverlayRunnable)
            binding.controlsOverlay.visibility = View.GONE
            binding.tvVideoStatus.visibility = View.GONE
        } else {
            binding.controlsOverlay.visibility = View.VISIBLE
            setOverlayVisible(true)
            scheduleOverlayAutoHide()
            if (!isCameraOpened) {
                binding.tvVideoStatus.visibility = View.VISIBLE
            }
        }
    }

    override fun onDestroy() {
        releaseAllResources()
        ioScope.cancel()
        super.onDestroy()
    }

    private fun releaseAllResources() {
        mainHandler.removeCallbacksAndMessages(null)
        try {
            unregisterReceiver(notificationActionReceiver)
        } catch (_: Exception) {
        }
        try {
            cameraHelper?.setFrameCallback(null, 0)
            cameraHelper?.releaseAll()
        } catch (_: Exception) {
        }
        isFrameCallbackAttached = false
        cameraHelper = null
        isBufferingActive = false
        ringBuffer.clear()

        abandonAudioFocus()
        exoPlayer?.release()
        exoPlayer = null

        try {
            notificationManager.cancel(MEDIA_NOTIFICATION_ID)
            mediaSession?.isActive = false
            mediaSession?.release()
        } catch (_: Exception) {
        }
        mediaSession = null

        frameEncoderExecutor.shutdownNow()
        decodeExecutor.shutdownNow()
    }

    private fun configureFullscreen() {
        WindowCompat.setDecorFitsSystemWindows(window, false)
        WindowInsetsControllerCompat(window, binding.rootContainer).apply {
            hide(WindowInsetsCompat.Type.systemBars())
            systemBarsBehavior =
                WindowInsetsControllerCompat.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE
        }
    }

    private fun applyDynamicOrientation(videoActive: Boolean) {
        val target = if (videoActive) {
            ActivityInfo.SCREEN_ORIENTATION_SENSOR_LANDSCAPE
        } else {
            ActivityInfo.SCREEN_ORIENTATION_PORTRAIT
        }
        if (requestedOrientation != target) {
            requestedOrientation = target
        }
    }

    private fun enterPipModeIfSupported() {
        if (isFinishing || isDestroyed) return
        if (!packageManager.hasSystemFeature(PackageManager.FEATURE_PICTURE_IN_PICTURE)) {
            Toast.makeText(this, "PiP not supported on this device", Toast.LENGTH_SHORT).show()
            return
        }
        try {
            val params = PictureInPictureParams.Builder()
                .setAspectRatio(Rational(16, 9))
                .build()
            enterPictureInPictureMode(params)
        } catch (e: Exception) {
            Log.e(TAG, "enterPictureInPictureMode failed", e)
            Toast.makeText(
                this,
                "PiP error: ${e.message ?: e::class.java.simpleName}",
                Toast.LENGTH_LONG
            ).show()
        }
    }

    private fun initUvcCamera() {
        binding.uvcSurfaceView.setAspectRatio(16, 9)
        binding.uvcSurfaceView.holder.addCallback(object : SurfaceHolder.Callback {
            override fun surfaceCreated(holder: SurfaceHolder) {
                this@MainActivity.isSurfaceReady = true
                if (this@MainActivity.isCameraOpened) {
                    cameraHelper?.addSurface(holder.surface, false)
                }
            }

            override fun surfaceChanged(
                holder: SurfaceHolder,
                format: Int,
                width: Int,
                height: Int
            ) = Unit

            override fun surfaceDestroyed(holder: SurfaceHolder) {
                this@MainActivity.isSurfaceReady = false
                try {
                    cameraHelper?.removeSurface(holder.surface)
                } catch (_: Exception) {
                }
            }
        })

        cameraHelper = CameraHelper().apply {
            try {
                videoCaptureConfig.setAudioCaptureEnable(false)
            } catch (_: Exception) {
            }

            setStateCallback(object : ICameraHelper.StateCallback {
                override fun onAttach(device: UsbDevice) {
                    if (isUvcVideoDevice(device)) {
                        runOnUiThread {
                            applyDynamicOrientation(videoActive = true)
                            binding.tvCaptureInfo.text =
                                "UVC: Attached (${device.productName ?: "Capture Card"})"
                            binding.tvVideoStatus.visibility = View.VISIBLE
                            binding.tvVideoStatus.text = "Requesting USB permission..."
                        }
                        if (hasCameraPermission()) {
                            selectDevice(device)
                        }
                    }
                }

                override fun onDeviceOpen(device: UsbDevice, isFirstOpen: Boolean) {
                    openCamera()
                }

                override fun onCameraOpen(device: UsbDevice) {
                    val mjpegSize = selectStrict1080pMjpegSize(supportedSizeList)
                    if (mjpegSize == null) {
                        runOnUiThread {
                            this@MainActivity.isCameraOpened = false
                            this@MainActivity.isFrameCallbackAttached = false
                            applyDynamicOrientation(videoActive = false)
                            binding.tvCaptureInfo.text = "UVC: Blocked (No 1080p MJPEG)"
                            binding.tvVideoStatus.visibility = View.VISIBLE
                            binding.tvVideoStatus.text =
                                "Device rejected: 1920x1080 MJPEG is required (YUY2 disabled for Galaxy A24 stability)"
                        }
                        try {
                            closeCamera()
                        } catch (_: Exception) {
                        }
                        return
                    }

                    this@MainActivity.activeVideoWidth = mjpegSize.width
                    this@MainActivity.activeVideoHeight = mjpegSize.height
                    this@MainActivity.activeVideoFps = mjpegSize.fps.coerceAtLeast(1)

                    try {
                        previewSize = mjpegSize
                        startPreview()
                        this@MainActivity.isCameraOpened = true
                        this@MainActivity.isFrameCallbackAttached = false

                        if (this@MainActivity.isSurfaceReady) {
                            addSurface(binding.uvcSurfaceView.holder.surface, false)
                        }

                        // Zero-overhead LIVE mode: attach frame callback only if timeshift is active
                        if (isBufferingActive) {
                            setFrameCaptureEnabled(true)
                        }

                        runOnUiThread {
                            applyDynamicOrientation(videoActive = true)
                            binding.uvcSurfaceView.setAspectRatio(
                                this@MainActivity.activeVideoWidth,
                                this@MainActivity.activeVideoHeight
                            )
                            binding.tvVideoStatus.visibility = View.GONE
                            binding.tvCaptureInfo.text =
                                "UVC: ${this@MainActivity.activeVideoWidth}x${this@MainActivity.activeVideoHeight} MJPEG @ ${this@MainActivity.activeVideoFps}fps"
                            scheduleOverlayAutoHide()
                        }
                    } catch (e: Exception) {
                        this@MainActivity.isCameraOpened = false
                        this@MainActivity.isFrameCallbackAttached = false
                        runOnUiThread {
                            applyDynamicOrientation(videoActive = false)
                            binding.tvVideoStatus.visibility = View.VISIBLE
                            binding.tvVideoStatus.text = "UVC Error: ${e.message}"
                        }
                    }
                }

                override fun onCameraClose(device: UsbDevice) {
                    this@MainActivity.isCameraOpened = false
                    this@MainActivity.isFrameCallbackAttached = false
                    try {
                        setFrameCallback(null, 0)
                        if (this@MainActivity.isSurfaceReady) {
                            removeSurface(binding.uvcSurfaceView.holder.surface)
                        }
                    } catch (_: Exception) {
                    }
                    runOnUiThread {
                        binding.tvCaptureInfo.text = "UVC: Closed"
                        if (!isBufferingActive) {
                            applyDynamicOrientation(videoActive = false)
                        }
                    }
                }

                override fun onDeviceClose(device: UsbDevice) {
                    this@MainActivity.isCameraOpened = false
                    this@MainActivity.isFrameCallbackAttached = false
                }

                override fun onDetach(device: UsbDevice) {
                    this@MainActivity.isCameraOpened = false
                    this@MainActivity.isFrameCallbackAttached = false
                    runOnUiThread {
                        binding.tvCaptureInfo.text = "UVC: Disconnected"
                        if (isLiveMode()) {
                            applyDynamicOrientation(videoActive = false)
                        }
                        binding.tvVideoStatus.visibility = View.VISIBLE
                        binding.tvVideoStatus.text =
                            "Connect USB Capture Card (1080p MJPEG)\nTap here for Matches & 3-Slot Switcher"
                    }
                }

                override fun onCancel(device: UsbDevice) {
                    runOnUiThread {
                        applyDynamicOrientation(videoActive = false)
                        binding.tvVideoStatus.visibility = View.VISIBLE
                        binding.tvVideoStatus.text =
                            "USB permission denied. Reconnect capture card."
                    }
                }
            })
        }
    }

    private fun selectStrict1080pMjpegSize(sizes: List<Size>?): Size? {
        if (sizes.isNullOrEmpty()) return null

        val mjpeg1080Candidates = sizes.filter {
            it.type == UVCCamera.UVC_VS_FRAME_MJPEG &&
                it.width == 1920 &&
                it.height == 1080
        }
        if (mjpeg1080Candidates.isEmpty()) return null

        var bestSize: Size? = null
        var bestScore = -1

        for (candidate in mjpeg1080Candidates) {
            val fpsOptions = buildList {
                if (candidate.fps > 0) add(candidate.fps)
                candidate.fpsList?.let { addAll(it) }
            }.distinct()

            val chosenFps = if (prefer60Fps) {
                when {
                    60 in fpsOptions -> 60
                    fpsOptions.any { it >= 30 } ->
                        fpsOptions.filter { it >= 30 }.maxOrNull() ?: 60
                    30 in fpsOptions -> 30
                    else -> fpsOptions.maxOrNull() ?: 30
                }
            } else {
                when {
                    30 in fpsOptions -> 30
                    fpsOptions.any { it in 24..30 } ->
                        fpsOptions.filter { it in 24..30 }.maxOrNull() ?: 30
                    60 in fpsOptions -> 60
                    else -> fpsOptions.maxOrNull() ?: 30
                }
            }

            val score = if (prefer60Fps) {
                when {
                    chosenFps == 60 -> 30_000
                    chosenFps >= 30 -> 20_000 + chosenFps
                    else -> chosenFps
                }
            } else {
                when {
                    chosenFps == 30 -> 30_000
                    chosenFps in 24..29 -> 20_000 + chosenFps
                    chosenFps > 30 -> 10_000 - abs(chosenFps - 30)
                    else -> chosenFps
                }
            }

            if (score > bestScore) {
                bestScore = score
                candidate.fps = chosenFps
                bestSize = candidate
            }
        }
        return bestSize
    }

    private fun setFrameCaptureEnabled(enabled: Boolean) {
        val helper = cameraHelper ?: return
        if (!isCameraOpened) {
            isFrameCallbackAttached = false
            return
        }
        if (enabled && !isFrameCallbackAttached) {
            try {
                helper.setFrameCallback(uvcFrameCallback, UVCCamera.PIXEL_FORMAT_NV21)
                isFrameCallbackAttached = true
            } catch (_: Exception) {
            }
        } else if (!enabled && isFrameCallbackAttached) {
            try {
                helper.setFrameCallback(null, 0)
            } catch (_: Exception) {
            }
            isFrameCallbackAttached = false
        }
    }

    private val uvcFrameCallback = IFrameCallback { frameBuffer: ByteBuffer ->
        if (!isBufferingActive) return@IFrameCallback

        val remaining = frameBuffer.remaining()
        if (remaining <= 0) return@IFrameCallback

        // Single in-flight guard ensures reusableNv21Buffer is never touched concurrently
        if (!isEncodingFrame.compareAndSet(false, true)) return@IFrameCallback

        val timestampMs = System.currentTimeMillis()
        val width = activeVideoWidth
        val height = activeVideoHeight

        if (reusableNv21Buffer.size < remaining) {
            reusableNv21Buffer = ByteArray(remaining)
        }
        frameBuffer.get(reusableNv21Buffer, 0, remaining)

        try {
            frameEncoderExecutor.execute {
                try {
                    if (!isBufferingActive) return@execute
                    val jpegBytes = if (remaining >= 2 &&
                        reusableNv21Buffer[0] == 0xFF.toByte() &&
                        reusableNv21Buffer[1] == 0xD8.toByte()
                    ) {
                        reusableNv21Buffer.copyOf(remaining)
                    } else {
                        val expectedNv21Size = width * height * 3 / 2
                        if (remaining < expectedNv21Size) return@execute
                        jpegOutputStream.reset()
                        val yuvImage =
                            YuvImage(reusableNv21Buffer, ImageFormat.NV21, width, height, null)
                        yuvImage.compressToJpeg(
                            Rect(0, 0, width, height),
                            JPEG_QUALITY,
                            jpegOutputStream
                        )
                        jpegOutputStream.toByteArray()
                    }
                    if (isBufferingActive) {
                        ringBuffer.push(jpegBytes, timestampMs)
                    }
                } catch (_: Exception) {
                } finally {
                    isEncodingFrame.set(false)
                }
            }
        } catch (_: RejectedExecutionException) {
            isEncodingFrame.set(false)
        }
    }

    private fun ensureCameraPermissionAndScan() {
        if (hasCameraPermission()) {
            scanAndSelectExistingUsbDevice()
        } else {
            requestCameraPermissionLauncher.launch(Manifest.permission.CAMERA)
        }
    }

    private fun hasCameraPermission(): Boolean {
        return ContextCompat.checkSelfPermission(
            this,
            Manifest.permission.CAMERA
        ) == PackageManager.PERMISSION_GRANTED
    }

    private fun scanAndSelectExistingUsbDevice() {
        val usbManager = getSystemService(Context.USB_SERVICE) as UsbManager
        val device = usbManager.deviceList.values.firstOrNull { isUvcVideoDevice(it) }
        if (device != null && !isCameraOpened) {
            applyDynamicOrientation(videoActive = true)
            cameraHelper?.selectDevice(device)
        } else if (!isCameraOpened) {
            applyDynamicOrientation(videoActive = false)
            binding.tvVideoStatus.visibility = View.VISIBLE
            binding.tvVideoStatus.text =
                "Connect USB Capture Card (1080p MJPEG)\nTap here for Matches & 3-Slot Switcher"
        }
    }

    private fun isUvcVideoDevice(device: UsbDevice): Boolean {
        if (device.deviceClass == 239 && device.deviceSubclass == 2) return true
        for (i in 0 until device.interfaceCount) {
            if (device.getInterface(i).interfaceClass == 14) return true
        }
        return false
    }

    private fun isLiveMode(): Boolean = timeshiftOffsetMs <= 0L && !isVideoPaused && !isBufferingActive

    private fun updateDynamicBufferWindow() {
        if (timeshiftOffsetMs == 0L && !isVideoPaused) {
            isBufferingActive = false
            setFrameCaptureEnabled(false)
            ringBuffer.clear()
        } else {
            isBufferingActive = true
            setFrameCaptureEnabled(true)
            val neededMs = getCurrentEffectiveDelayMs() + 1_500L
            ringBuffer.setTargetWindowMs(neededMs)
        }
    }

    private fun toggleVideoPauseResume() {
        if (!isCameraOpened && ringBuffer.isEmpty()) {
            Toast.makeText(this, "No active UVC video frames yet", Toast.LENGTH_SHORT).show()
            return
        }

        if (!isVideoPaused) {
            isVideoPaused = true
            hasPausedFrameRendered = false
            pausedTargetTimestampMs = System.currentTimeMillis() - timeshiftOffsetMs
            if (timeshiftOffsetMs == 0L) {
                timeshiftOffsetMs = 100L
            }
            updateDynamicBufferWindow()
            renderTimeshiftFrameAt(pausedTargetTimestampMs)
        } else {
            val computedOffset = (System.currentTimeMillis() - pausedTargetTimestampMs)
                .coerceIn(0L, MAX_TIMESHIFT_MS)
            isVideoPaused = false
            timeshiftOffsetMs = computedOffset
            if (timeshiftOffsetMs <= 150L) {
                goLive()
                return
            }
            updateDynamicBufferWindow()
        }
        syncActiveSlotDelayInMemory()
        updateDvrControlsUi()
        updateTelemetryUi()
        scheduleOverlayAutoHide()
    }

    private fun adjustTimeshiftBy(deltaMs: Long) {
        if (!isCameraOpened && ringBuffer.isEmpty()) {
            Toast.makeText(this, "Connect USB capture card first", Toast.LENGTH_SHORT).show()
            return
        }

        if (deltaMs >= 0L && !isBufferingActive && !isVideoPaused) {
            return
        }

        val bufferedDuration = ringBuffer.availableDurationMs()
        val maxAllowedOffset = if (bufferedDuration >= MIN_TIMESHIFT_MS) {
            maxOf(bufferedDuration, timeshiftOffsetMs).coerceIn(MIN_TIMESHIFT_MS, MAX_TIMESHIFT_MS)
        } else {
            MAX_TIMESHIFT_MS
        }

        if (isVideoPaused) {
            pausedTargetTimestampMs += deltaMs
            val now = System.currentTimeMillis()
            val newOffset = (now - pausedTargetTimestampMs).coerceIn(0L, maxAllowedOffset)
            pausedTargetTimestampMs = now - newOffset
            timeshiftOffsetMs = newOffset
            updateDynamicBufferWindow()
            renderTimeshiftFrameAt(pausedTargetTimestampMs)
        } else {
            val newOffset = (timeshiftOffsetMs - deltaMs).coerceIn(0L, maxAllowedOffset)
            if (newOffset <= 100L) {
                goLive()
                return
            } else {
                timeshiftOffsetMs = newOffset
                updateDynamicBufferWindow()
                renderTimeshiftFrameAt(System.currentTimeMillis() - timeshiftOffsetMs)
            }
        }

        syncActiveSlotDelayInMemory()
        updateDvrControlsUi()
        updateTelemetryUi()
        scheduleOverlayAutoHide()
    }

    private fun goLive() {
        isVideoPaused = false
        hasPausedFrameRendered = false
        timeshiftOffsetMs = 0L
        updateDynamicBufferWindow()
        binding.timeshiftImageView.setImageBitmap(null)
        binding.timeshiftImageView.visibility = View.GONE
        syncActiveSlotDelayInMemory()
        if (!isCameraOpened) {
            applyDynamicOrientation(videoActive = false)
        }
        updateDvrControlsUi()
        updateTelemetryUi()
        scheduleOverlayAutoHide()
    }

    private fun renderTimeshiftFrameAt(targetTimestampMs: Long) {
        val frame = ringBuffer.getFrameAt(targetTimestampMs) ?: return
        if (!isDecodingDisplayFrame.compareAndSet(false, true)) return

        try {
            decodeExecutor.execute {
                try {
                    val options = BitmapFactory.Options().apply {
                        inMutable = true
                        inPreferredConfig = Bitmap.Config.RGB_565
                        reusableDecodeBitmap?.let { existing ->
                            if (!existing.isRecycled &&
                                existing.width == activeVideoWidth &&
                                existing.height == activeVideoHeight
                            ) {
                                inBitmap = existing
                            }
                        }
                    }

                    val decoded = try {
                        BitmapFactory.decodeByteArray(
                            frame.jpegBytes,
                            0,
                            frame.jpegBytes.size,
                            options
                        )
                    } catch (_: IllegalArgumentException) {
                        options.inBitmap = null
                        BitmapFactory.decodeByteArray(
                            frame.jpegBytes,
                            0,
                            frame.jpegBytes.size,
                            options
                        )
                    }

                    if (decoded != null) {
                        reusableDecodeBitmap = decoded
                        runOnUiThread {
                            if (isBufferingActive && !isLiveMode() && !isDestroyed) {
                                binding.timeshiftImageView.visibility = View.VISIBLE
                                binding.timeshiftImageView.setImageBitmap(decoded)
                                if (isVideoPaused) {
                                    hasPausedFrameRendered = true
                                }
                            }
                        }
                    }
                } catch (_: Exception) {
                } finally {
                    isDecodingDisplayFrame.set(false)
                }
            }
        } catch (_: RejectedExecutionException) {
            isDecodingDisplayFrame.set(false)
        }
    }

    private fun updateDvrControlsUi() {
        binding.btnVideoPauseResume.text = if (isVideoPaused) "Resume" else "Pause"

        val displayedOffsetMs = if (isVideoPaused) {
            (System.currentTimeMillis() - pausedTargetTimestampMs).coerceIn(0L, MAX_TIMESHIFT_MS)
        } else {
            timeshiftOffsetMs
        }

        if (!isUserScrubbingTimeshift) {
            val progress = (300 - (displayedOffsetMs / 100L).toInt()).coerceIn(0, 300)
            binding.seekTimeshift.progress = progress
        }

        when {
            isVideoPaused -> {
                binding.tvOffsetBadge.text =
                    String.format(Locale.US, "II -%.1fs", displayedOffsetMs / 1000.0)
                binding.tvOffsetBadge.setBackgroundColor(Color.parseColor("#0277BD"))
            }

            !isBufferingActive || displayedOffsetMs <= 100L -> {
                binding.tvOffsetBadge.text = "LIVE"
                binding.tvOffsetBadge.setBackgroundColor(Color.parseColor("#C62828"))
            }

            else -> {
                binding.tvOffsetBadge.text =
                    String.format(Locale.US, "-%.1fs", displayedOffsetMs / 1000.0)
                binding.tvOffsetBadge.setBackgroundColor(Color.parseColor("#EF6C00"))
            }
        }
    }

    private fun updateTelemetryUi() {
        if (!isBufferingActive) {
            binding.tvBufferInfo.text = "DVR RAM: Idle (0 MB)"
            return
        }
        val durationSec = ringBuffer.availableDurationMs() / 1000.0
        val targetSec = ringBuffer.targetWindowMs() / 1000.0
        val usedMb = ringBuffer.totalBytes() / (1024.0 * 1024.0)
        binding.tvBufferInfo.text = String.format(
            Locale.US,
            "DVR RAM: %.1fs / %.1fs (%.0f MB)",
            durationSec,
            targetSec,
            usedMb
        )
        if (isVideoPaused) {
            updateDvrControlsUi()
        }
    }

    @OptIn(UnstableApi::class)
    private fun initAudioPlayer() {
        val httpFactory = DefaultHttpDataSource.Factory()
            .setAllowCrossProtocolRedirects(true)
            .setConnectTimeoutMs(10_000)
            .setReadTimeoutMs(15_000)
            .setUserAgent("MatchSyncUVC/1.0 (Android; ExoPlayer)")

        val dataSourceFactory = DefaultDataSource.Factory(this, httpFactory)

        val audioAttributes = AudioAttributes.Builder()
            .setUsage(C.USAGE_MEDIA)
            .setContentType(C.AUDIO_CONTENT_TYPE_SPEECH)
            .build()

        exoPlayer = ExoPlayer.Builder(this)
            .setMediaSourceFactory(DefaultMediaSourceFactory(dataSourceFactory))
            .setAudioAttributes(audioAttributes, false)
            .setHandleAudioBecomingNoisy(true)
            .build().apply {
                volume = if (isDuckedByFocus) {
                    (currentVolumePercent / 100f) * 0.20f
                } else {
                    currentVolumePercent / 100f
                }
                addListener(object : Player.Listener {
                    override fun onPlaybackStateChanged(playbackState: Int) {
                        updateAudioStatusUi()
                        updateMediaNotification()
                    }

                    override fun onIsPlayingChanged(isPlaying: Boolean) {
                        if (isPlaying) {
                            audioRetryCount = 0
                        }
                        updateAudioStatusUi()
                        updateMediaNotification()
                    }

                    override fun onPlayerError(error: PlaybackException) {
                        Log.w(TAG, "ExoPlayer error: ${error.errorCodeName}", error)
                        binding.btnAudioPlayPause.text = "Play"
                        if (currentAudioUrl.isNotBlank() &&
                            !isAudioManuallyPaused &&
                            !isPausedByTransientFocusLoss &&
                            audioRetryCount < MAX_AUDIO_RETRIES
                        ) {
                            audioRetryCount++
                            binding.tvAudioStatus.text =
                                "Audio: Retry $audioRetryCount/$MAX_AUDIO_RETRIES..."
                            binding.tvAudioStatus.setTextColor(Color.parseColor("#FFE082"))
                            mainHandler.removeCallbacks(audioRetryRunnable)
                            mainHandler.postDelayed(audioRetryRunnable, AUDIO_RETRY_DELAY_MS)
                        } else {
                            binding.tvAudioStatus.text = "Audio Err: ${error.errorCodeName}"
                            binding.tvAudioStatus.setTextColor(Color.parseColor("#EF9A9A"))
                        }
                        updateMediaNotification()
                    }
                })
            }
    }

    private fun requestAudioFocusIfNeeded() {
        val attrs = AndroidAudioAttributes.Builder()
            .setUsage(AndroidAudioAttributes.USAGE_MEDIA)
            .setContentType(AndroidAudioAttributes.CONTENT_TYPE_SPEECH)
            .build()

        val req = audioFocusRequest ?: AudioFocusRequest.Builder(AudioManager.AUDIOFOCUS_GAIN)
            .setAudioAttributes(attrs)
            .setAcceptsDelayedFocusGain(true)
            .setWillPauseWhenDucked(false)
            .setOnAudioFocusChangeListener(audioFocusChangeListener, mainHandler)
            .build()
            .also { audioFocusRequest = it }

        audioManager.requestAudioFocus(req)
    }

    private fun abandonAudioFocus() {
        audioFocusRequest?.let { req ->
            try {
                audioManager.abandonAudioFocusRequest(req)
            } catch (_: Exception) {
            }
        }
    }

    private fun connectAudioInput(
        rawInput: String,
        autoPlay: Boolean = true,
        channelName: String = "",
        matchTitle: String = ""
    ) {
        val normalized = normalizeStreamInput(rawInput)
        if (normalized.isBlank()) {
            Toast.makeText(
                this,
                "Enter an HTTP URL, token, or M3U/M3U8 link",
                Toast.LENGTH_SHORT
            ).show()
            return
        }

        binding.etStreamUrl.setText(normalized)
        isAudioManuallyPaused = false
        isPausedByTransientFocusLoss = false
        audioRetryCount = 0

        if (normalized.substringBefore("?").endsWith(".m3u", ignoreCase = true)) {
            fetchAndParseRemoteM3u(normalized)
        } else {
            connectAudioStream(normalized, autoPlay, channelName, matchTitle)
        }
    }

    private fun normalizeStreamInput(raw: String): String {
        val collapsed = if (raw.contains("http://", ignoreCase = true) ||
            raw.contains("https://", ignoreCase = true)
        ) {
            raw.replace(Regex("\\s+"), "")
        } else {
            raw.trim()
        }
        val trimmed = collapsed.trimEnd('#').trim()
        if (trimmed.isEmpty()) return ""
        if (trimmed.startsWith("http://", ignoreCase = true) ||
            trimmed.startsWith("https://", ignoreCase = true)
        ) {
            return trimmed.trimEnd('#').trim()
        }
        val baseUrl = prefs.getString(KEY_LAST_URL, DEFAULT_ANIS_FM_TEMPLATE)
            ?.takeIf { it.isNotBlank() }
            ?: DEFAULT_ANIS_FM_TEMPLATE
        val built = if (baseUrl.contains("token=")) {
            baseUrl.replace(Regex("token=[^&]+"), "token=$trimmed")
        } else {
            "http://radio.anisfm.vip/live/it/1?token=$trimmed"
        }
        return built.trimEnd('#').trim()
    }

    private fun connectAudioStream(
        url: String,
        autoPlay: Boolean = true,
        channelName: String = "",
        matchTitle: String = ""
    ) {
        val player = exoPlayer ?: return
        val cleanUrl = url.trim().trimEnd('#').trim()
        if (cleanUrl.isBlank()) return

        mainHandler.removeCallbacks(audioRetryRunnable)
        currentAudioUrl = cleanUrl
        currentChannelName = channelName.trim()
        if (matchTitle.isNotBlank()) {
            currentMatchTitle = matchTitle.trim()
        } else if (currentMatchTitle.isBlank()) {
            currentMatchTitle = quickSlots[activeSlotIndex].matchTitle
        }

        if (autoPlay) {
            isAudioManuallyPaused = false
            isPausedByTransientFocusLoss = false
            requestAudioFocusIfNeeded()
            ensureNotificationPermissionRequested()
        }

        val activeSlot = quickSlots[activeSlotIndex]
        activeSlot.audioUrl = cleanUrl
        if (currentChannelName.isNotBlank()) {
            activeSlot.commentaryName = currentChannelName
        }
        if (currentMatchTitle.isNotBlank()) {
            activeSlot.matchTitle = currentMatchTitle
        }

        prefs.edit()
            .putString(KEY_LAST_URL, cleanUrl)
            .putString(KEY_LAST_CHANNEL_NAME, currentChannelName)
            .putString(KEY_LAST_MATCH_TITLE, currentMatchTitle)
            .apply()

        val labelSuffix = if (currentChannelName.isNotEmpty()) " ($currentChannelName)" else ""
        binding.tvAudioStatus.text = "S${activeSlotIndex + 1}: Connecting$labelSuffix..."
        binding.tvAudioStatus.setTextColor(Color.parseColor("#FFE082"))

        val mediaItem = MediaItem.fromUri(cleanUrl)
        player.setMediaItem(mediaItem)
        player.prepare()
        player.playWhenReady = autoPlay
        updateAudioStatusUi()
        updateMediaNotification(forcePlaying = autoPlay)
    }

    private fun toggleAudioPlayPause() {
        val player = exoPlayer ?: return
        if (currentAudioUrl.isBlank()) {
            val fieldUrl = binding.etStreamUrl.text.toString().trim()
            if (fieldUrl.isNotBlank()) {
                connectAudioInput(fieldUrl, autoPlay = true)
            } else {
                showQuickMatchHubDialog()
            }
            return
        }

        if (player.isPlaying || (player.playWhenReady && player.playbackState == Player.STATE_BUFFERING)) {
            isAudioManuallyPaused = true
            isPausedByTransientFocusLoss = false
            mainHandler.removeCallbacks(audioRetryRunnable)
            player.pause()
            updateAudioStatusUi()
            updateMediaNotification(forcePlaying = false)
        } else {
            isAudioManuallyPaused = false
            isPausedByTransientFocusLoss = false
            audioRetryCount = 0
            requestAudioFocusIfNeeded()
            ensureNotificationPermissionRequested()
            if (player.playbackState == Player.STATE_IDLE ||
                player.playbackState == Player.STATE_ENDED ||
                player.playerError != null
            ) {
                connectAudioStream(
                    currentAudioUrl,
                    autoPlay = true,
                    channelName = currentChannelName,
                    matchTitle = currentMatchTitle
                )
            } else {
                player.seekToDefaultPosition()
                player.play()
                updateAudioStatusUi()
                updateMediaNotification(forcePlaying = true)
            }
        }
        scheduleOverlayAutoHide()
    }

    private fun reconnectAudio() {
        val url = currentAudioUrl.ifBlank {
            normalizeStreamInput(binding.etStreamUrl.text.toString())
        }
        if (url.isNotBlank()) {
            isAudioManuallyPaused = false
            isPausedByTransientFocusLoss = false
            audioRetryCount = 0
            connectAudioStream(
                url,
                autoPlay = true,
                channelName = currentChannelName,
                matchTitle = currentMatchTitle
            )
        } else {
            Toast.makeText(this, "No audio URL to reconnect", Toast.LENGTH_SHORT).show()
        }
        scheduleOverlayAutoHide()
    }

    private fun updateAudioStatusUi() {
        val player = exoPlayer
        val slotPrefix = "S${activeSlotIndex + 1}"
        val nameLabel = if (currentChannelName.isNotEmpty()) " • $currentChannelName" else ""

        if (player == null) {
            binding.tvAudioStatus.text = "$slotPrefix: Stopped"
            binding.btnAudioPlayPause.text = "Play"
            return
        }

        when {
            player.playerError != null -> {
                binding.btnAudioPlayPause.text = "Play"
            }

            player.playbackState == Player.STATE_BUFFERING -> {
                binding.tvAudioStatus.text = "$slotPrefix: Buffering$nameLabel"
                binding.tvAudioStatus.setTextColor(Color.parseColor("#FFE082"))
                binding.btnAudioPlayPause.text = if (player.playWhenReady) "Pause" else "Play"
            }

            player.isPlaying -> {
                binding.tvAudioStatus.text = "$slotPrefix: Live$nameLabel"
                binding.tvAudioStatus.setTextColor(Color.parseColor("#A5D6A7"))
                binding.btnAudioPlayPause.text = "Pause"
            }

            player.playbackState == Player.STATE_READY -> {
                binding.tvAudioStatus.text = "$slotPrefix: Paused$nameLabel"
                binding.tvAudioStatus.setTextColor(Color.parseColor("#B0BEC5"))
                binding.btnAudioPlayPause.text = "Play"
            }

            else -> {
                binding.tvAudioStatus.text = "$slotPrefix: Ready$nameLabel"
                binding.tvAudioStatus.setTextColor(Color.parseColor("#B0BEC5"))
                binding.btnAudioPlayPause.text = "Play"
            }
        }
    }

    private fun initMediaSessionAndNotifications() {
        val channel = NotificationChannel(
            MEDIA_CHANNEL_ID,
            "MatchSync Commentary",
            NotificationManager.IMPORTANCE_LOW
        ).apply {
            description = "Ongoing live match commentary controls"
            setShowBadge(false)
            lockscreenVisibility = Notification.VISIBILITY_PUBLIC
        }
        notificationManager.createNotificationChannel(channel)

        mediaSession = MediaSession(this, "MatchSyncMediaSession").apply {
            setCallback(object : MediaSession.Callback() {
                override fun onPlay() {
                    runOnUiThread {
                        if (exoPlayer?.isPlaying != true) {
                            toggleAudioPlayPause()
                        }
                    }
                }

                override fun onPause() {
                    runOnUiThread {
                        if (exoPlayer?.isPlaying == true) {
                            toggleAudioPlayPause()
                        }
                    }
                }
            })
            isActive = true
        }

        ContextCompat.registerReceiver(
            this,
            notificationActionReceiver,
            IntentFilter(ACTION_NOTIFICATION_TOGGLE_AUDIO),
            ContextCompat.RECEIVER_NOT_EXPORTED
        )
    }

    private fun ensureNotificationPermissionRequested() {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU && !hasRequestedNotificationPerm) {
            val granted = ContextCompat.checkSelfPermission(
                this,
                Manifest.permission.POST_NOTIFICATIONS
            ) == PackageManager.PERMISSION_GRANTED
            if (!granted) {
                hasRequestedNotificationPerm = true
                requestNotificationPermissionLauncher.launch(Manifest.permission.POST_NOTIFICATIONS)
            }
        }
    }

    private fun canPostNotifications(): Boolean {
        return if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
            ContextCompat.checkSelfPermission(
                this,
                Manifest.permission.POST_NOTIFICATIONS
            ) == PackageManager.PERMISSION_GRANTED
        } else {
            true
        }
    }

    private fun updateMediaNotification(forcePlaying: Boolean? = null) {
        if (isFinishing || isDestroyed || currentAudioUrl.isBlank()) return
        if (!canPostNotifications()) return

        val player = exoPlayer
        val isPlayingState = forcePlaying ?: (
            player?.isPlaying == true ||
                (player?.playWhenReady == true &&
                    !isAudioManuallyPaused &&
                    !isPausedByTransientFocusLoss &&
                    player.playerError == null &&
                    player.playbackState != Player.STATE_ENDED)
            )

        val title = currentMatchTitle.ifBlank {
            quickSlots[activeSlotIndex].matchTitle.ifBlank { "MatchSync Live" }
        }
        val subtitle = currentChannelName.ifBlank {
            quickSlots[activeSlotIndex].commentaryName.ifBlank { "Live Commentary" }
        }

        val theme = resolveBrandStyle(title, subtitle)
        val badgeBitmap = createChannelBadgeBitmap(theme.badgeText, theme.bgColor, theme.accentColor)

        mediaSession?.let { session ->
            session.isActive = true
            val metadata = MediaMetadata.Builder()
                .putString(MediaMetadata.METADATA_KEY_TITLE, title)
                .putString(MediaMetadata.METADATA_KEY_ARTIST, subtitle)
                .putBitmap(MediaMetadata.METADATA_KEY_ALBUM_ART, badgeBitmap)
                .build()
            session.setMetadata(metadata)

            val state = PlaybackState.Builder()
                .setActions(
                    PlaybackState.ACTION_PLAY or
                        PlaybackState.ACTION_PAUSE or
                        PlaybackState.ACTION_PLAY_PAUSE or
                        PlaybackState.ACTION_STOP
                )
                .setState(
                    if (isPlayingState) PlaybackState.STATE_PLAYING else PlaybackState.STATE_PAUSED,
                    PlaybackState.PLAYBACK_POSITION_UNKNOWN,
                    1.0f
                )
                .build()
            session.setPlaybackState(state)
        }

        val openAppIntent = PendingIntent.getActivity(
            this,
            100,
            Intent(this, MainActivity::class.java).apply {
                flags = Intent.FLAG_ACTIVITY_SINGLE_TOP or Intent.FLAG_ACTIVITY_CLEAR_TOP
            },
            PendingIntent.FLAG_UPDATE_CURRENT or PendingIntent.FLAG_IMMUTABLE
        )

        val toggleIntent = PendingIntent.getBroadcast(
            this,
            101,
            Intent(ACTION_NOTIFICATION_TOGGLE_AUDIO).setPackage(packageName),
            PendingIntent.FLAG_UPDATE_CURRENT or PendingIntent.FLAG_IMMUTABLE
        )

        val actionIcon = if (isPlayingState) {
            android.R.drawable.ic_media_pause
        } else {
            android.R.drawable.ic_media_play
        }
        val actionLabel = if (isPlayingState) "Pause" else "Play"

        val mediaStyle = Notification.MediaStyle()
            .setShowActionsInCompactView(0)
        mediaSession?.sessionToken?.let { token ->
            mediaStyle.setMediaSession(token)
        }

        val notification = Notification.Builder(this, MEDIA_CHANNEL_ID)
            .setSmallIcon(actionIcon)
            .setLargeIcon(badgeBitmap)
            .setContentTitle(title)
            .setContentText(subtitle)
            .setSubText("Slot ${activeSlotIndex + 1}")
            .setColor(theme.bgColor)
            .setColorized(true)
            .setOngoing(isPlayingState)
            .setOnlyAlertOnce(true)
            .setVisibility(Notification.VISIBILITY_PUBLIC)
            .setContentIntent(openAppIntent)
            .addAction(
                Notification.Action.Builder(
                    Icon.createWithResource(this, actionIcon),
                    actionLabel,
                    toggleIntent
                ).build()
            )
            .setStyle(mediaStyle)
            .build()

        try {
            notificationManager.notify(MEDIA_NOTIFICATION_ID, notification)
        } catch (_: SecurityException) {
        }
    }

    private fun resolveBrandStyle(title: String, commentary: String): BrandStyle {
        val combined = "$title $commentary".lowercase(Locale.US)
        return when {
            combined.contains("5 gold") || combined.contains("ucl") ||
                combined.contains("champions") ->
                BrandStyle(
                    bgColor = Color.parseColor("#8E0000"),
                    accentColor = Color.parseColor("#FFB300"),
                    badgeText = "5G"
                )

            combined.contains("one 2") || combined.contains("one2") ->
                BrandStyle(
                    bgColor = Color.parseColor("#0D47A1"),
                    accentColor = Color.parseColor("#42A5F5"),
                    badgeText = "O2"
                )

            combined.contains("one") ->
                BrandStyle(
                    bgColor = Color.parseColor("#1565C0"),
                    accentColor = Color.parseColor("#64B5F6"),
                    badgeText = "ONE"
                )

            combined.contains("5 sport") || combined.contains("5 stars") ||
                combined.contains("5 plus") || combined.contains("5 live") ->
                BrandStyle(
                    bgColor = Color.parseColor("#AD1457"),
                    accentColor = Color.parseColor("#F48FB1"),
                    badgeText = "5S"
                )

            combined.contains("bein") || combined.contains("sport") ||
                combined.contains("max") ->
                BrandStyle(
                    bgColor = Color.parseColor("#5E17EB"),
                    accentColor = Color.parseColor("#B388FF"),
                    badgeText = "SP"
                )

            combined.contains("italy") || combined.contains("starz") ||
                combined.contains("serie") ->
                BrandStyle(
                    bgColor = Color.parseColor("#00695C"),
                    accentColor = Color.parseColor("#4DB6AC"),
                    badgeText = "IT"
                )

            combined.contains("shasha") ->
                BrandStyle(
                    bgColor = Color.parseColor("#2E7D32"),
                    accentColor = Color.parseColor("#81C784"),
                    badgeText = "SH"
                )

            combined.contains("de") || combined.contains("bundes") ||
                combined.contains("german") ->
                BrandStyle(
                    bgColor = Color.parseColor("#B71C1C"),
                    accentColor = Color.parseColor("#FF8A80"),
                    badgeText = "DE"
                )

            combined.contains("thm8h") ->
                BrandStyle(
                    bgColor = Color.parseColor("#004D40"),
                    accentColor = Color.parseColor("#80CBC4"),
                    badgeText = "SA"
                )

            else ->
                BrandStyle(
                    bgColor = Color.parseColor("#283593"),
                    accentColor = Color.parseColor("#7986CB"),
                    badgeText = "FM"
                )
        }
    }

    private fun createChannelBadgeBitmap(
        label: String,
        bgColor: Int,
        accentColor: Int
    ): Bitmap {
        val size = 128
        val bitmap = Bitmap.createBitmap(size, size, Bitmap.Config.ARGB_8888)
        val canvas = Canvas(bitmap)

        val bgPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = bgColor
            style = Paint.Style.FILL
        }
        canvas.drawRoundRect(RectF(0f, 0f, size.toFloat(), size.toFloat()), 24f, 24f, bgPaint)

        val accentPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = accentColor
            style = Paint.Style.STROKE
            strokeWidth = 6f
        }
        canvas.drawRoundRect(
            RectF(6f, 6f, (size - 6).toFloat(), (size - 6).toFloat()),
            20f,
            20f,
            accentPaint
        )

        val textPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE
            textSize = if (label.length >= 3) 40f else 48f
            typeface = Typeface.create(Typeface.DEFAULT, Typeface.BOLD)
            textAlign = Paint.Align.CENTER
        }
        val textY = (size / 2f) - ((textPaint.descent() + textPaint.ascent()) / 2f)
        canvas.drawText(label, size / 2f, textY, textPaint)

        return bitmap
    }

    private fun showQuickMatchHubDialog() {
        val fpsLabel = if (prefer60Fps) "60fps (PC Monitor)" else "30fps (Match Mode)"
        val options = arrayOf(
            "3-Slot Quick Switcher (Current: Slot ${activeSlotIndex + 1})",
            "Fetch Today's Matches (GitHub Match Center)",
            "Amos Channels → Pick Imported M3U Audio",
            "Assign Current Stream to a Slot",
            "Video FPS Mode: 30fps / 60fps ($fpsLabel)"
        )

        AlertDialog.Builder(this)
            .setTitle("Match & Commentary Hub")
            .setItems(options) { _, which ->
                when (which) {
                    0 -> showThreeSlotSwitcherDialog()
                    1 -> fetchAndShowGithubMatches()
                    2 -> showAmosPresetsDialog()
                    3 -> showAssignCurrentToSlotDialog()
                    4 -> toggleFpsModePreference()
                }
            }
            .setNegativeButton("Close", null)
            .show()
    }

    private fun toggleFpsModePreference() {
        prefer60Fps = !prefer60Fps
        prefs.edit().putBoolean(KEY_PREFER_60FPS, prefer60Fps).apply()
        val modeLabel = if (prefer60Fps) "60fps (PC Monitor)" else "30fps (Match Mode)"
        val msg = if (isCameraOpened) {
            "Video FPS Mode: $modeLabel — reconnect capture card to apply"
        } else {
            "Video FPS Mode set to $modeLabel"
        }
        Toast.makeText(this, msg, Toast.LENGTH_LONG).show()
    }

    private fun showThreeSlotSwitcherDialog() {
        val labels = quickSlots.mapIndexed { idx, slot ->
            val activeTag = if (idx == activeSlotIndex) " [ACTIVE]" else ""
            val delayMs = if (idx == activeSlotIndex) getCurrentEffectiveDelayMs() else {
                slotSessionDelayMs[slotKey(idx)] ?: 0L
            }
            val delayLabel = if (delayMs > 100L) {
                String.format(Locale.US, " • Delay -%.1fs", delayMs / 1000.0)
            } else {
                " • LIVE"
            }
            val audioLabel = slot.commentaryName.ifBlank {
                if (slot.audioUrl.isBlank()) "No audio set" else "Stream ready"
            }
            "Slot ${idx + 1}$activeTag: ${slot.matchTitle}\n$audioLabel$delayLabel"
        }.toTypedArray()

        AlertDialog.Builder(this)
            .setTitle("3-Slot Quick Match Switcher")
            .setItems(labels) { _, which ->
                switchToQuickSlot(which)
            }
            .setNeutralButton("Assign Current") { _, _ ->
                showAssignCurrentToSlotDialog()
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun showAssignCurrentToSlotDialog() {
        val labels = quickSlots.mapIndexed { idx, slot ->
            "Save into Slot ${idx + 1} (${slot.matchTitle})"
        }.toTypedArray()

        AlertDialog.Builder(this)
            .setTitle("Save Current Match & Audio to Slot")
            .setItems(labels) { _, targetIdx ->
                val url = currentAudioUrl.ifBlank {
                    normalizeStreamInput(binding.etStreamUrl.text.toString())
                }
                val title = currentMatchTitle.ifBlank {
                    currentChannelName.ifBlank { "Match ${targetIdx + 1}" }
                }
                val commentary = currentChannelName.ifBlank { "Live Commentary" }
                quickSlots[targetIdx] = QuickMatchSlot(title, commentary, url)
                slotSessionDelayMs[slotKey(targetIdx)] = getCurrentEffectiveDelayMs()
                activeSlotIndex = targetIdx
                updateAudioStatusUi()
                updateMediaNotification()
                Toast.makeText(
                    this,
                    "Saved '$title' to Slot ${targetIdx + 1}",
                    Toast.LENGTH_SHORT
                ).show()
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun switchToQuickSlot(targetIndex: Int) {
        if (targetIndex !in quickSlots.indices) return

        slotSessionDelayMs[slotKey(activeSlotIndex)] = getCurrentEffectiveDelayMs()

        activeSlotIndex = targetIndex
        val slot = quickSlots[targetIndex]

        val targetDelayMs = slotSessionDelayMs[slotKey(targetIndex)] ?: 0L
        if (targetDelayMs <= 100L) {
            isVideoPaused = false
            hasPausedFrameRendered = false
            timeshiftOffsetMs = 0L
            updateDynamicBufferWindow()
            binding.timeshiftImageView.setImageBitmap(null)
            binding.timeshiftImageView.visibility = View.GONE
        } else {
            isVideoPaused = false
            hasPausedFrameRendered = false
            timeshiftOffsetMs = targetDelayMs
            updateDynamicBufferWindow()
            if (isCameraOpened || !ringBuffer.isEmpty()) {
                renderTimeshiftFrameAt(System.currentTimeMillis() - timeshiftOffsetMs)
            }
        }
        updateDvrControlsUi()
        updateTelemetryUi()

        currentMatchTitle = slot.matchTitle
        if (slot.audioUrl.isNotBlank()) {
            binding.etStreamUrl.setText(slot.audioUrl)
            isAudioManuallyPaused = false
            audioRetryCount = 0
            connectAudioStream(
                slot.audioUrl,
                autoPlay = true,
                channelName = slot.commentaryName.ifBlank { slot.matchTitle },
                matchTitle = slot.matchTitle
            )
        } else {
            currentChannelName = slot.commentaryName
            updateAudioStatusUi()
            updateMediaNotification()
            Toast.makeText(
                this,
                "Slot ${targetIndex + 1} has no audio URL yet — pick a match or preset",
                Toast.LENGTH_SHORT
            ).show()
        }
    }

    private fun getCurrentEffectiveDelayMs(): Long {
        return when {
            isVideoPaused ->
                (System.currentTimeMillis() - pausedTargetTimestampMs).coerceIn(0L, MAX_TIMESHIFT_MS)

            isBufferingActive -> timeshiftOffsetMs
            else -> 0L
        }
    }

    private fun slotKey(index: Int): String = "slot_$index"

    private fun fetchAndShowGithubMatches() {
        Toast.makeText(this, "Fetching matches...", Toast.LENGTH_SHORT).show()
        ioScope.launch {
            val matches = withContext(Dispatchers.IO) {
                fetchGithubMatchesIo()
            }

            if (isFinishing || isDestroyed) return@launch

            if (matches.isEmpty()) {
                AlertDialog.Builder(this@MainActivity)
                    .setTitle("No Matches Available")
                    .setMessage(
                        "Could not load matches from GitHub or no matches scheduled right now.\nOpen Amos Channels instead?"
                    )
                    .setPositiveButton("Amos Channels") { _, _ -> showAmosPresetsDialog() }
                    .setNegativeButton("Close", null)
                    .show()
                return@launch
            }

            showMatchesCardDialog(matches)
        }
    }

    private fun fetchGithubMatchesIo(): List<MatchItem> {
        var conn: HttpURLConnection? = null
        return try {
            conn = (URL(MATCHES_JSON_URL).openConnection() as HttpURLConnection).apply {
                connectTimeout = 6_000
                readTimeout = 6_000
                instanceFollowRedirects = true
                setRequestProperty("User-Agent", "MatchSyncUVC/1.0")
                setRequestProperty("Accept", "application/json")
            }

            if (conn.responseCode !in 200..299) return emptyList()

            val body = conn.inputStream.bufferedReader(Charsets.UTF_8).use { it.readText() }
            val root = JSONObject(body)
            val arr = root.optJSONArray("matches") ?: return emptyList()
            val list = ArrayList<MatchItem>(arr.length())
            for (i in 0 until arr.length()) {
                val obj = arr.optJSONObject(i) ?: continue
                val title = obj.optString("title").trim()
                if (title.isEmpty()) continue
                list.add(
                    MatchItem(
                        title = title,
                        league = obj.optString("league").trim(),
                        time = obj.optString("time").trim(),
                        amos = obj.optString("amos").trim(),
                        anis = obj.optString("anis").trim()
                    )
                )
            }
            list
        } catch (_: Exception) {
            emptyList()
        } finally {
            try {
                conn?.disconnect()
            } catch (_: Exception) {
            }
        }
    }

    private fun showMatchesCardDialog(matches: List<MatchItem>) {
        val scrollView = ScrollView(this).apply {
            setBackgroundColor(Color.parseColor("#121418"))
            setPadding(dp(12), dp(8), dp(12), dp(8))
        }

        val container = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            layoutParams = ViewGroup.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.WRAP_CONTENT
            )
        }
        scrollView.addView(container)

        val dialog = AlertDialog.Builder(this)
            .setTitle("Today's Matches (${matches.size})")
            .setView(scrollView)
            .setNeutralButton("Amos Channels") { _, _ -> showAmosPresetsDialog() }
            .setNegativeButton("Close", null)
            .create()

        for (match in matches) {
            val card = LinearLayout(this).apply {
                orientation = LinearLayout.VERTICAL
                background = GradientDrawable().apply {
                    setColor(Color.parseColor("#1E222A"))
                    cornerRadius = dp(10).toFloat()
                    setStroke(dp(1), Color.parseColor("#2E3440"))
                }
                setPadding(dp(12), dp(10), dp(12), dp(10))
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                ).apply {
                    bottomMargin = dp(8)
                }
            }

            val row1 = LinearLayout(this).apply {
                orientation = LinearLayout.HORIZONTAL
                gravity = Gravity.CENTER_VERTICAL
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                )
            }

            val tvTitle = TextView(this).apply {
                text = match.title
                setTextColor(Color.WHITE)
                textSize = 14f
                setTypeface(Typeface.DEFAULT, Typeface.BOLD)
                maxLines = 2
                ellipsize = TextUtils.TruncateAt.END
                layoutParams = LinearLayout.LayoutParams(
                    0,
                    LinearLayout.LayoutParams.WRAP_CONTENT,
                    1f
                ).apply {
                    marginEnd = dp(8)
                }
            }
            row1.addView(tvTitle)

            val slotColors = arrayOf("#5E17EB", "#1565C0", "#00695C")
            for (slotIdx in 0 until 3) {
                val pill = TextView(this).apply {
                    text = "S${slotIdx + 1}"
                    setTextColor(Color.WHITE)
                    textSize = 11f
                    setTypeface(Typeface.DEFAULT, Typeface.BOLD)
                    gravity = Gravity.CENTER
                    setPadding(dp(9), dp(5), dp(9), dp(5))
                    background = GradientDrawable().apply {
                        setColor(Color.parseColor(slotColors[slotIdx]))
                        cornerRadius = dp(14).toFloat()
                    }
                    layoutParams = LinearLayout.LayoutParams(
                        LinearLayout.LayoutParams.WRAP_CONTENT,
                        LinearLayout.LayoutParams.WRAP_CONTENT
                    ).apply {
                        if (slotIdx > 0) marginStart = dp(5)
                    }
                    isClickable = true
                    isFocusable = true
                    setOnClickListener {
                        dialog.dismiss()
                        assignMatchToSlot(slotIdx, match)
                    }
                }
                row1.addView(pill)
            }
            card.addView(row1)

            val row2 = LinearLayout(this).apply {
                orientation = LinearLayout.HORIZONTAL
                gravity = Gravity.CENTER_VERTICAL
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                ).apply {
                    topMargin = dp(5)
                }
            }

            val tvMeta = TextView(this).apply {
                text = listOf(match.amos, match.anis)
                    .filter { it.isNotBlank() }
                    .joinToString(" • ")
                setTextColor(Color.parseColor("#90A4AE"))
                textSize = 12f
                maxLines = 1
                ellipsize = TextUtils.TruncateAt.END
                layoutParams = LinearLayout.LayoutParams(
                    0,
                    LinearLayout.LayoutParams.WRAP_CONTENT,
                    1f
                ).apply {
                    marginEnd = dp(8)
                }
            }
            row2.addView(tvMeta)

            val tvTime = TextView(this).apply {
                text = match.time
                setTextColor(Color.parseColor("#80CBC4"))
                textSize = 12f
                setTypeface(Typeface.DEFAULT, Typeface.BOLD)
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.WRAP_CONTENT,
                    LinearLayout.LayoutParams.WRAP_CONTENT
                )
            }
            row2.addView(tvTime)
            card.addView(row2)

            container.addView(card)
        }

        dialog.show()
    }

    private fun assignMatchToSlot(slotIndex: Int, match: MatchItem) {
        if (slotIndex !in quickSlots.indices) return

        slotSessionDelayMs[slotKey(activeSlotIndex)] = getCurrentEffectiveDelayMs()

        val matchedChannel = findBestM3uChannelForAnis(match.anis)
        val channelName = matchedChannel?.name ?: match.anis.ifBlank { match.amos }
        val channelUrl = matchedChannel?.url ?: currentAudioUrl

        quickSlots[slotIndex] = QuickMatchSlot(match.title, channelName, channelUrl)
        activeSlotIndex = slotIndex
        currentMatchTitle = match.title

        val targetDelayMs = slotSessionDelayMs[slotKey(slotIndex)] ?: 0L
        if (targetDelayMs <= 100L) {
            isVideoPaused = false
            hasPausedFrameRendered = false
            timeshiftOffsetMs = 0L
            updateDynamicBufferWindow()
            binding.timeshiftImageView.setImageBitmap(null)
            binding.timeshiftImageView.visibility = View.GONE
        } else {
            isVideoPaused = false
            hasPausedFrameRendered = false
            timeshiftOffsetMs = targetDelayMs
            updateDynamicBufferWindow()
            if (isCameraOpened || !ringBuffer.isEmpty()) {
                renderTimeshiftFrameAt(System.currentTimeMillis() - timeshiftOffsetMs)
            }
        }
        updateDvrControlsUi()
        updateTelemetryUi()

        if (channelUrl.isNotBlank()) {
            binding.etStreamUrl.setText(channelUrl)
            isAudioManuallyPaused = false
            audioRetryCount = 0
            connectAudioStream(
                channelUrl,
                autoPlay = true,
                channelName = channelName,
                matchTitle = match.title
            )
        } else {
            currentChannelName = channelName
            updateAudioStatusUi()
            updateMediaNotification()
            Toast.makeText(
                this,
                "Assigned to S${slotIndex + 1}. Import M3U to auto-play $channelName",
                Toast.LENGTH_LONG
            ).show()
        }
    }

    private fun findBestM3uChannelForAnis(anisHint: String): M3uChannel? {
        if (m3uChannels.isEmpty() || anisHint.isBlank()) return null

        val normalizedHint = anisHint.lowercase(Locale.US).replace(Regex("\\s+"), " ").trim()
        m3uChannels.firstOrNull {
            it.name.lowercase(Locale.US).replace(Regex("\\s+"), " ").trim() == normalizedHint
        }?.let { return it }

        m3uChannels.firstOrNull {
            val chNorm = it.name.lowercase(Locale.US).replace(Regex("\\s+"), " ").trim()
            chNorm.contains(normalizedHint) || normalizedHint.contains(chNorm)
        }?.let { return it }

        val hintTokens = normalizedHint.split(Regex("[^a-z0-9]+")).filter { it.isNotEmpty() }
        if (hintTokens.isEmpty()) return null

        var bestChannel: M3uChannel? = null
        var bestScore = 0

        for (channel in m3uChannels) {
            val chTokens = channel.name.lowercase(Locale.US)
                .split(Regex("[^a-z0-9]+"))
                .filter { it.isNotEmpty() }
            var score = 0
            for (token in hintTokens) {
                if (token in chTokens) {
                    score += if (token.all { it.isDigit() }) 3 else 2
                }
            }
            if (score > bestScore) {
                bestScore = score
                bestChannel = channel
            }
        }
        return if (bestScore >= 3) bestChannel else null
    }

    private fun showAmosPresetsDialog() {
        val names = AMOS_CHANNELS.toTypedArray()
        AlertDialog.Builder(this)
            .setTitle("Amos Channels")
            .setItems(names) { _, idx ->
                val amosChannel = AMOS_CHANNELS[idx]
                pickImportedM3uChannelForTitle(amosChannel)
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun pickImportedM3uChannelForTitle(matchTitle: String) {
        if (m3uChannels.isEmpty()) {
            AlertDialog.Builder(this)
                .setTitle("No M3U Channels Loaded")
                .setMessage(
                    "Import your M3U playlist first so you can pick the Anis audio channel for $matchTitle."
                )
                .setPositiveButton("Import M3U") { _, _ ->
                    openM3uDocumentLauncher.launch(
                        arrayOf(
                            "audio/x-mpegurl",
                            "application/vnd.apple.mpegurl",
                            "audio/mpegurl",
                            "text/plain",
                            "*/*"
                        )
                    )
                }
                .setNegativeButton("Cancel", null)
                .show()
            return
        }

        val labels = m3uChannels.map { it.name }.toTypedArray()
        AlertDialog.Builder(this)
            .setTitle("$matchTitle → Pick M3U Channel")
            .setItems(labels) { _, idx ->
                val selected = m3uChannels[idx]
                slotSessionDelayMs[slotKey(activeSlotIndex)] = getCurrentEffectiveDelayMs()
                quickSlots[activeSlotIndex] =
                    QuickMatchSlot(matchTitle, selected.name, selected.url)
                currentMatchTitle = matchTitle
                binding.etStreamUrl.setText(selected.url)
                isAudioManuallyPaused = false
                audioRetryCount = 0
                connectAudioStream(
                    selected.url,
                    autoPlay = true,
                    channelName = selected.name,
                    matchTitle = matchTitle
                )
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun dp(value: Int): Int = (value * resources.displayMetrics.density).toInt()

    private fun loadM3uFromUri(uri: Uri) {
        ioScope.launch {
            val result = withContext(Dispatchers.IO) {
                try {
                    val stream = contentResolver.openInputStream(uri)
                        ?: return@withContext Result.failure<String>(
                            IllegalStateException("Unable to open selected file")
                        )
                    val text = stream.bufferedReader(Charsets.UTF_8).use { it.readText() }
                    Result.success(text)
                } catch (e: Exception) {
                    Result.failure(e)
                }
            }

            result.onFailure { err ->
                Toast.makeText(
                    this@MainActivity,
                    "Failed to read M3U/TXT file: ${err.message ?: "Unreadable file"}",
                    Toast.LENGTH_LONG
                ).show()
            }.onSuccess { content ->
                if (content.isBlank()) {
                    Toast.makeText(
                        this@MainActivity,
                        "Selected M3U/TXT file is empty",
                        Toast.LENGTH_SHORT
                    ).show()
                } else {
                    applyParsedM3uContent(content, fallbackUrl = uri.toString())
                }
            }
        }
    }

    private fun fetchAndParseRemoteM3u(url: String) {
        binding.tvAudioStatus.text = "Loading M3U..."
        ioScope.launch {
            val content = withContext(Dispatchers.IO) {
                try {
                    val conn = (URL(url).openConnection() as HttpURLConnection).apply {
                        connectTimeout = 8_000
                        readTimeout = 8_000
                        instanceFollowRedirects = true
                    }
                    conn.inputStream.bufferedReader(Charsets.UTF_8).use { it.readText() }
                } catch (_: Exception) {
                    null
                }
            }
            if (content.isNullOrBlank()) {
                connectAudioStream(url, autoPlay = true)
            } else {
                applyParsedM3uContent(content, fallbackUrl = url)
            }
        }
    }

    private fun applyParsedM3uContent(content: String, fallbackUrl: String) {
        val parsed = M3uParser.parse(content)
        if (parsed.isEmpty()) {
            if (fallbackUrl.startsWith("http", ignoreCase = true)) {
                connectAudioStream(fallbackUrl, autoPlay = true)
            } else {
                Toast.makeText(
                    this,
                    "No playable HTTP stream URLs found in M3U/TXT file",
                    Toast.LENGTH_LONG
                ).show()
            }
            return
        }

        m3uChannels.clear()
        m3uChannels.addAll(parsed)
        saveM3uChannelsToPrefs()

        populateChannelsSpinner(selectedIndex = 0)

        val firstChannel = m3uChannels.first()
        binding.etStreamUrl.setText(firstChannel.url)
        connectAudioStream(
            firstChannel.url,
            autoPlay = true,
            channelName = firstChannel.name,
            matchTitle = currentMatchTitle.ifBlank { firstChannel.name }
        )
        Toast.makeText(
            this,
            "Loaded ${m3uChannels.size} channel(s): ${firstChannel.name}",
            Toast.LENGTH_SHORT
        ).show()
    }

    private fun populateChannelsSpinner(selectedIndex: Int) {
        if (m3uChannels.isEmpty()) {
            binding.channelSelectorRow.visibility = View.GONE
            return
        }
        suppressChannelSpinnerCallback = true
        channelsAdapter.clear()
        channelsAdapter.addAll(m3uChannels.map { it.name })
        channelsAdapter.notifyDataSetChanged()
        val safeIdx = selectedIndex.coerceIn(0, m3uChannels.lastIndex)
        binding.spinnerChannels.setSelection(safeIdx, false)
        suppressChannelSpinnerCallback = false
        binding.channelSelectorRow.visibility = View.VISIBLE
    }

    private fun saveM3uChannelsToPrefs() {
        val arr = JSONArray()
        for (channel in m3uChannels) {
            arr.put(JSONObject().apply {
                put("name", channel.name)
                put("url", channel.url)
            })
        }
        prefs.edit().putString(KEY_M3U_CHANNELS_JSON, arr.toString()).apply()
    }

    private fun loadSavedSettingsAndPresets() {
        prefer60Fps = prefs.getBoolean(KEY_PREFER_60FPS, false)

        val savedVolume = prefs.getInt(KEY_AUDIO_VOLUME, 100).coerceIn(0, 100)
        currentVolumePercent = savedVolume
        binding.seekAudioVolume.progress = currentVolumePercent
        exoPlayer?.volume = currentVolumePercent / 100f

        val jsonString = prefs.getString(KEY_PRESETS_JSON, null)
        presets.clear()
        if (!jsonString.isNullOrBlank()) {
            try {
                val arr = JSONArray(jsonString)
                for (i in 0 until arr.length()) {
                    val obj = arr.getJSONObject(i)
                    val name = obj.optString("name").trim()
                    val url = obj.optString("url").trim().trimEnd('#').trim()
                    if (name.isNotEmpty() && url.isNotEmpty()) {
                        presets.add(AudioPreset(name, url))
                    }
                }
            } catch (_: Exception) {
            }
        }
        if (presets.isEmpty()) {
            presets.add(AudioPreset("Anis FM Default", DEFAULT_ANIS_FM_TEMPLATE))
            savePresetsToPrefs()
        }
        refreshPresetsSpinner(selectIndex = -1)

        val m3uJson = prefs.getString(KEY_M3U_CHANNELS_JSON, null)
        m3uChannels.clear()
        if (!m3uJson.isNullOrBlank()) {
            try {
                val arr = JSONArray(m3uJson)
                for (i in 0 until arr.length()) {
                    val obj = arr.getJSONObject(i)
                    val name = obj.optString("name").trim()
                    val url = obj.optString("url").trim().trimEnd('#').trim()
                    if (name.isNotEmpty() && url.isNotEmpty()) {
                        m3uChannels.add(M3uChannel(name, url))
                    }
                }
            } catch (_: Exception) {
            }
        }

        val savedUrl = prefs.getString(KEY_LAST_URL, "")?.trim()?.trimEnd('#')?.trim().orEmpty()
        val savedChannelName = prefs.getString(KEY_LAST_CHANNEL_NAME, "")?.trim().orEmpty()
        val savedMatchTitle = prefs.getString(KEY_LAST_MATCH_TITLE, "")?.trim().orEmpty()

        if (m3uChannels.isNotEmpty()) {
            val matchedIndex = m3uChannels.indexOfFirst {
                (savedUrl.isNotEmpty() && it.url == savedUrl) ||
                    (savedChannelName.isNotEmpty() && it.name == savedChannelName)
            }.let { if (it >= 0) it else 0 }

            populateChannelsSpinner(selectedIndex = matchedIndex)

            if (savedUrl.isNotEmpty()) {
                currentAudioUrl = savedUrl
                currentChannelName = savedChannelName.ifEmpty {
                    m3uChannels.getOrNull(matchedIndex)?.name.orEmpty()
                }
            } else {
                val restored = m3uChannels[matchedIndex]
                currentAudioUrl = restored.url
                currentChannelName = restored.name
            }
            binding.etStreamUrl.setText(currentAudioUrl)
        } else if (savedUrl.isNotEmpty()) {
            currentAudioUrl = savedUrl
            currentChannelName = savedChannelName
            binding.etStreamUrl.setText(savedUrl)
        } else {
            currentAudioUrl = ""
            currentChannelName = ""
            binding.etStreamUrl.setText("")
        }

        currentMatchTitle = savedMatchTitle.ifEmpty { currentChannelName.ifEmpty { "Match 1" } }
        quickSlots[0] = QuickMatchSlot(currentMatchTitle, currentChannelName, currentAudioUrl)
        updateAudioStatusUi()
    }

    private fun saveCurrentPreset() {
        val url = normalizeStreamInput(binding.etStreamUrl.text.toString())
        if (url.isBlank()) {
            Toast.makeText(this, "Enter a stream URL or token first", Toast.LENGTH_SHORT).show()
            return
        }

        val rawName = binding.etPresetName.text.toString().trim()
        val name = rawName.ifEmpty {
            currentChannelName.ifEmpty {
                Uri.parse(url).host?.takeIf { it.isNotBlank() } ?: "Stream ${presets.size + 1}"
            }
        }

        val existingIndex = presets.indexOfFirst { it.name.equals(name, ignoreCase = true) }
        val targetIndex = if (existingIndex >= 0) {
            presets[existingIndex] = AudioPreset(name, url)
            existingIndex
        } else {
            presets.add(AudioPreset(name, url))
            presets.lastIndex
        }

        savePresetsToPrefs()
        binding.etPresetName.setText("")
        refreshPresetsSpinner(selectIndex = targetIndex + PRESET_HEADER_COUNT)
        Toast.makeText(this, "Saved preset: $name", Toast.LENGTH_SHORT).show()
    }

    private fun deleteSelectedPreset() {
        val spinnerPos = binding.spinnerPresets.selectedItemPosition
        val presetIdx = spinnerPos - PRESET_HEADER_COUNT
        if (presetIdx !in presets.indices) {
            Toast.makeText(this, "Select a saved preset to delete", Toast.LENGTH_SHORT).show()
            return
        }

        val removed = presets.removeAt(presetIdx)
        savePresetsToPrefs()
        refreshPresetsSpinner(selectIndex = 0)
        Toast.makeText(this, "Deleted: ${removed.name}", Toast.LENGTH_SHORT).show()
    }

    private fun refreshPresetsSpinner(selectIndex: Int) {
        suppressPresetSpinnerCallback = true
        presetsAdapter.clear()
        presetsAdapter.add("Select saved stream...")
        presetsAdapter.add("Quick 3-Slot Switcher...")
        presetsAdapter.add("Today's Matches (GitHub)...")
        presetsAdapter.add("Amos Channels (M3U)...")
        presetsAdapter.addAll(presets.map { it.name })
        presetsAdapter.notifyDataSetChanged()
        if (selectIndex in 0 until presetsAdapter.count) {
            binding.spinnerPresets.setSelection(selectIndex, false)
        }
        suppressPresetSpinnerCallback = false
    }

    private fun savePresetsToPrefs() {
        val arr = JSONArray()
        for (preset in presets) {
            arr.put(JSONObject().apply {
                put("name", preset.name)
                put("url", preset.url)
            })
        }
        prefs.edit().putString(KEY_PRESETS_JSON, arr.toString()).apply()
    }

    private fun initUiControls() {
        binding.rootContainer.setOnClickListener {
            if (isInPictureInPictureMode) return@setOnClickListener
            setOverlayVisible(!overlayVisible)
        }

        binding.tvVideoStatus.setOnClickListener { showQuickMatchHubDialog() }
        binding.tvAudioStatus.setOnClickListener { showQuickMatchHubDialog() }

        binding.btnPip.setOnClickListener { enterPipModeIfSupported() }
        binding.btnAudioPlayPause.setOnClickListener { toggleAudioPlayPause() }
        binding.btnAudioReconnect.setOnClickListener { reconnectAudio() }
        binding.btnToggleAudioPanel.setOnClickListener {
            setAudioPanelVisible(!isAudioPanelVisible)
        }
        binding.btnToggleAudioPanel.setOnLongClickListener {
            showQuickMatchHubDialog()
            true
        }

        binding.seekAudioVolume.setOnSeekBarChangeListener(object :
            SeekBar.OnSeekBarChangeListener {
            override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                currentVolumePercent = progress
                exoPlayer?.volume = if (isDuckedByFocus) {
                    (progress / 100f) * 0.20f
                } else {
                    progress / 100f
                }
                if (fromUser) {
                    prefs.edit().putInt(KEY_AUDIO_VOLUME, progress).apply()
                    scheduleOverlayAutoHide()
                }
            }

            override fun onStartTrackingTouch(seekBar: SeekBar?) = Unit
            override fun onStopTrackingTouch(seekBar: SeekBar?) = Unit
        })

        binding.btnPasteUrl.setOnClickListener {
            val clipboard = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
            val pasted =
                clipboard.primaryClip?.getItemAt(0)?.coerceToText(this)?.toString()?.trim()
            if (!pasted.isNullOrBlank()) {
                val normalized = normalizeStreamInput(pasted)
                binding.etStreamUrl.setText(normalized)
                Toast.makeText(this, "Pasted stream URL/token", Toast.LENGTH_SHORT).show()
            } else {
                Toast.makeText(this, "Clipboard is empty", Toast.LENGTH_SHORT).show()
            }
        }

        binding.btnConnectUrl.setOnClickListener {
            connectAudioInput(binding.etStreamUrl.text.toString(), autoPlay = true)
        }

        binding.btnImportM3u.setOnClickListener {
            openM3uDocumentLauncher.launch(
                arrayOf(
                    "audio/x-mpegurl",
                    "application/vnd.apple.mpegurl",
                    "audio/mpegurl",
                    "text/plain",
                    "*/*"
                )
            )
        }

        presetsAdapter = ArrayAdapter<String>(
            this,
            android.R.layout.simple_spinner_item,
            mutableListOf<String>("Select saved stream...")
        ).apply {
            setDropDownViewResource(android.R.layout.simple_spinner_dropdown_item)
        }
        binding.spinnerPresets.adapter = presetsAdapter
        binding.spinnerPresets.onItemSelectedListener =
            object : AdapterView.OnItemSelectedListener {
                override fun onItemSelected(
                    parent: AdapterView<*>?,
                    view: View?,
                    position: Int,
                    id: Long
                ) {
                    if (suppressPresetSpinnerCallback) return
                    when (position) {
                        1 -> {
                            resetPresetSpinnerToHint()
                            showThreeSlotSwitcherDialog()
                        }

                        2 -> {
                            resetPresetSpinnerToHint()
                            fetchAndShowGithubMatches()
                        }

                        3 -> {
                            resetPresetSpinnerToHint()
                            showAmosPresetsDialog()
                        }

                        else -> {
                            val presetIdx = position - PRESET_HEADER_COUNT
                            if (presetIdx in presets.indices) {
                                val preset = presets[presetIdx]
                                binding.etStreamUrl.setText(preset.url)
                                connectAudioInput(
                                    preset.url,
                                    autoPlay = true,
                                    channelName = preset.name,
                                    matchTitle = preset.name
                                )
                                Toast.makeText(
                                    this@MainActivity,
                                    "Switched to: ${preset.name}",
                                    Toast.LENGTH_SHORT
                                ).show()
                            }
                        }
                    }
                }

                override fun onNothingSelected(parent: AdapterView<*>?) = Unit
            }

        binding.btnSavePreset.setOnClickListener { saveCurrentPreset() }
        binding.btnDeletePreset.setOnClickListener { deleteSelectedPreset() }

        channelsAdapter = ArrayAdapter<String>(
            this,
            android.R.layout.simple_spinner_item,
            mutableListOf<String>()
        ).apply {
            setDropDownViewResource(android.R.layout.simple_spinner_dropdown_item)
        }
        binding.spinnerChannels.adapter = channelsAdapter
        binding.spinnerChannels.onItemSelectedListener =
            object : AdapterView.OnItemSelectedListener {
                override fun onItemSelected(
                    parent: AdapterView<*>?,
                    view: View?,
                    position: Int,
                    id: Long
                ) {
                    if (suppressChannelSpinnerCallback) return
                    if (position in m3uChannels.indices) {
                        val channel = m3uChannels[position]
                        binding.etStreamUrl.setText(channel.url)
                        isAudioManuallyPaused = false
                        audioRetryCount = 0
                        connectAudioStream(
                            channel.url,
                            autoPlay = true,
                            channelName = channel.name,
                            matchTitle = currentMatchTitle.ifBlank { channel.name }
                        )
                    }
                }

                override fun onNothingSelected(parent: AdapterView<*>?) = Unit
            }

        binding.btnVideoPauseResume.setOnClickListener { toggleVideoPauseResume() }
        binding.btnSeekMinus5s.setOnClickListener { adjustTimeshiftBy(-5_000L) }
        binding.btnSeekMinus1s.setOnClickListener { adjustTimeshiftBy(-1_000L) }
        binding.btnSeekMinusHalf.setOnClickListener { adjustTimeshiftBy(-500L) }
        binding.btnSeekPlusHalf.setOnClickListener { adjustTimeshiftBy(+500L) }
        binding.btnSeekPlus1s.setOnClickListener { adjustTimeshiftBy(+1_000L) }
        binding.btnGoLive.setOnClickListener { goLive() }

        binding.seekTimeshift.setOnSeekBarChangeListener(object :
            SeekBar.OnSeekBarChangeListener {
            override fun onStartTrackingTouch(seekBar: SeekBar?) {
                isUserScrubbingTimeshift = true
                mainHandler.removeCallbacks(hideOverlayRunnable)
            }

            override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                if (!fromUser) return
                if (!isCameraOpened && ringBuffer.isEmpty()) return

                val bufferedDuration = ringBuffer.availableDurationMs()
                val maxAllowed = if (bufferedDuration >= MIN_TIMESHIFT_MS) {
                    bufferedDuration.coerceIn(0L, MAX_TIMESHIFT_MS)
                } else {
                    MAX_TIMESHIFT_MS
                }
                val requestedOffsetMs = ((300 - progress) * 100L).coerceIn(0L, maxAllowed)

                if (requestedOffsetMs <= 100L && !isVideoPaused) {
                    timeshiftOffsetMs = 0L
                    updateDynamicBufferWindow()
                    binding.timeshiftImageView.visibility = View.GONE
                } else {
                    timeshiftOffsetMs = requestedOffsetMs
                    val targetTs = System.currentTimeMillis() - requestedOffsetMs
                    if (isVideoPaused) {
                        pausedTargetTimestampMs = targetTs
                    }
                    updateDynamicBufferWindow()
                    renderTimeshiftFrameAt(targetTs)
                }
                syncActiveSlotDelayInMemory()
                updateDvrControlsUi()
                updateTelemetryUi()
            }

            override fun onStopTrackingTouch(seekBar: SeekBar?) {
                isUserScrubbingTimeshift = false
                if (timeshiftOffsetMs <= 100L && !isVideoPaused) {
                    goLive()
                } else {
                    updateDynamicBufferWindow()
                    scheduleOverlayAutoHide()
                }
            }
        })
    }

    private fun resetPresetSpinnerToHint() {
        suppressPresetSpinnerCallback = true
        binding.spinnerPresets.setSelection(0, false)
        suppressPresetSpinnerCallback = false
    }

    private fun syncActiveSlotDelayInMemory() {
        slotSessionDelayMs[slotKey(activeSlotIndex)] = getCurrentEffectiveDelayMs()
    }

    private fun setOverlayVisible(visible: Boolean) {
        overlayVisible = visible
        binding.controlsOverlay.visibility = if (visible) View.VISIBLE else View.GONE
        if (visible) {
            scheduleOverlayAutoHide()
        } else {
            mainHandler.removeCallbacks(hideOverlayRunnable)
            setAudioPanelVisible(false)
        }
    }

    private fun setAudioPanelVisible(visible: Boolean) {
        isAudioPanelVisible = visible
        binding.audioConfigPanel.visibility = if (visible) View.VISIBLE else View.GONE
        if (visible) {
            mainHandler.removeCallbacks(hideOverlayRunnable)
        } else {
            scheduleOverlayAutoHide()
        }
    }

    private fun scheduleOverlayAutoHide() {
        mainHandler.removeCallbacks(hideOverlayRunnable)
        if (!isAudioPanelVisible &&
            !isUserScrubbingTimeshift &&
            !isInPictureInPictureMode &&
            isCameraOpened
        ) {
            mainHandler.postDelayed(hideOverlayRunnable, OVERLAY_AUTO_HIDE_MS)
        }
    }

    data class AudioPreset(val name: String, val url: String)
    data class M3uChannel(val name: String, val url: String)
    data class MjpegFrame(val timestampMs: Long, val jpegBytes: ByteArray)
    data class QuickMatchSlot(var matchTitle: String, var commentaryName: String, var audioUrl: String)
    data class MatchItem(
        val title: String,
        val league: String,
        val time: String,
        val amos: String,
        val anis: String
    )

    data class BrandStyle(val bgColor: Int, val accentColor: Int, val badgeText: String)

    class MjpegRingBuffer(
        private val maxMemoryBytes: Long
    ) {
        @Volatile
        private var dynamicWindowMs: Long = 10_000L

        private val lock = Any()
        private val frames = ArrayDeque<MjpegFrame>(1024)
        private var currentBytes: Long = 0L

        fun setTargetWindowMs(windowMs: Long) {
            val clamped = windowMs.coerceIn(2_000L, 30_000L)
            dynamicWindowMs = clamped
            synchronized(lock) {
                if (frames.size <= 1) return
                val newestTs = frames.last().timestampMs
                while (frames.size > 1 &&
                    ((newestTs - frames.first().timestampMs > clamped) ||
                        (currentBytes > maxMemoryBytes))
                ) {
                    val removed = frames.removeFirst()
                    currentBytes -= removed.jpegBytes.size
                }
            }
        }

        fun targetWindowMs(): Long = dynamicWindowMs

        fun push(jpegBytes: ByteArray, timestampMs: Long) {
            synchronized(lock) {
                frames.addLast(MjpegFrame(timestampMs, jpegBytes))
                currentBytes += jpegBytes.size

                val limitMs = dynamicWindowMs
                while (frames.size > 1 &&
                    ((timestampMs - frames.first().timestampMs > limitMs) ||
                        (currentBytes > maxMemoryBytes))
                ) {
                    val removed = frames.removeFirst()
                    currentBytes -= removed.jpegBytes.size
                }
            }
        }

        fun getFrameAt(targetTimestampMs: Long): MjpegFrame? {
            synchronized(lock) {
                val count = frames.size
                if (count == 0) return null
                if (targetTimestampMs <= frames.first().timestampMs) return frames.first()
                if (targetTimestampMs >= frames.last().timestampMs) return frames.last()

                var low = 0
                var high = count - 1
                while (low <= high) {
                    val mid = (low + high) ushr 1
                    val midTs = frames[mid].timestampMs
                    when {
                        midTs < targetTimestampMs -> low = mid + 1
                        midTs > targetTimestampMs -> high = mid - 1
                        else -> return frames[mid]
                    }
                }

                val left = frames[(low - 1).coerceIn(0, count - 1)]
                val right = frames[low.coerceIn(0, count - 1)]
                return if (abs(left.timestampMs - targetTimestampMs) <=
                    abs(right.timestampMs - targetTimestampMs)
                ) {
                    left
                } else {
                    right
                }
            }
        }

        fun availableDurationMs(): Long {
            synchronized(lock) {
                if (frames.size < 2) return 0L
                return (frames.last().timestampMs - frames.first().timestampMs)
                    .coerceIn(0L, dynamicWindowMs)
            }
        }

        fun totalBytes(): Long = synchronized(lock) { currentBytes }

        fun isEmpty(): Boolean = synchronized(lock) { frames.isEmpty() }

        fun clear() {
            synchronized(lock) {
                frames.clear()
                currentBytes = 0L
            }
        }
    }

    object M3uParser {
        private val TVG_NAME_REGEX = Regex("""tvg-name\s*=\s*"([^"]+)"""", RegexOption.IGNORE_CASE)

        fun parse(rawContent: String): List<M3uChannel> {
            val cleaned = rawContent.removePrefix("\uFEFF")
            val lines = cleaned.lines().map { it.trim() }.filter { it.isNotEmpty() }
            val result = mutableListOf<M3uChannel>()
            var pendingTitle: String? = null
            var lastLineWasUrl = false

            for (line in lines) {
                if (line.startsWith("#EXTINF:", ignoreCase = true)) {
                    val afterComma = line.substringAfterLast(',', "").trim()
                    val tvgName = TVG_NAME_REGEX.find(line)?.groupValues?.getOrNull(1)?.trim().orEmpty()
                    pendingTitle = when {
                        afterComma.isNotEmpty() -> afterComma
                        tvgName.isNotEmpty() -> tvgName
                        else -> null
                    }
                    lastLineWasUrl = false
                } else if (line.startsWith("#")) {
                    lastLineWasUrl = false
                    continue
                } else if (line.startsWith("http://", ignoreCase = true) ||
                    line.startsWith("https://", ignoreCase = true)
                ) {
                    val cleanUrl = line.trimEnd('#').trim()
                    val cleanPath = cleanUrl.substringBefore("?")
                    if (cleanPath.endsWith(".ts", ignoreCase = true) ||
                        cleanPath.endsWith(".aac", ignoreCase = true) ||
                        cleanPath.endsWith(".m4s", ignoreCase = true)
                    ) {
                        lastLineWasUrl = false
                        continue
                    }
                    val title = pendingTitle?.takeIf { it.isNotEmpty() } ?: "Channel ${result.size + 1}"
                    result.add(M3uChannel(title, cleanUrl))
                    pendingTitle = null
                    lastLineWasUrl = true
                } else if (lastLineWasUrl &&
                    result.isNotEmpty() &&
                    (line.startsWith("?") ||
                        line.startsWith("&") ||
                        line.startsWith("token=", ignoreCase = true))
                ) {
                    val last = result.last()
                    val fragment = line.trim().trimEnd('#').trim()
                    val joinedUrl = when {
                        last.url.endsWith("?") || last.url.endsWith("&") ->
                            last.url + fragment.trimStart('?', '&')

                        fragment.startsWith("?") || fragment.startsWith("&") ->
                            last.url + fragment

                        last.url.contains("?") -> "${last.url}&$fragment"
                        else -> "${last.url}?$fragment"
                    }
                    result[result.lastIndex] = last.copy(url = joinedUrl.trimEnd('#').trim())
                } else {
                    lastLineWasUrl = false
                }
            }
            return result
        }
    }

    companion object {
        private const val TAG = "MatchSyncUVC"
        private const val MIN_TIMESHIFT_MS = 1_000L
        private const val MAX_TIMESHIFT_MS = 30_000L
        private const val MAX_RING_BUFFER_BYTES = 250L * 1024L * 1024L
        private const val JPEG_QUALITY = 92
        private const val TIMESHIFT_RENDER_INTERVAL_MS = 33L
        private const val OVERLAY_AUTO_HIDE_MS = 5_000L
        private const val AUDIO_RETRY_DELAY_MS = 1_500L
        private const val MAX_AUDIO_RETRIES = 3
        private const val PRESET_HEADER_COUNT = 4

        private const val MATCHES_JSON_URL =
            "https://raw.githubusercontent.com/vyod6/Match-center-phone/refs/heads/main/matches.json"

        private const val MEDIA_CHANNEL_ID = "matchsync_live_media"
        private const val MEDIA_NOTIFICATION_ID = 4041
        private const val ACTION_NOTIFICATION_TOGGLE_AUDIO =
            "com.matchsync.uvc.ACTION_TOGGLE_AUDIO"

        private const val PREFS_NAME = "matchsync_prefs"
        private const val KEY_PREFER_60FPS = "prefer_60fps"
        private const val KEY_LAST_URL = "last_audio_url"
        private const val KEY_LAST_CHANNEL_NAME = "last_channel_name"
        private const val KEY_LAST_MATCH_TITLE = "last_match_title"
        private const val KEY_M3U_CHANNELS_JSON = "last_m3u_channels_json"
        private const val KEY_AUDIO_VOLUME = "audio_volume_percent"
        private const val KEY_PRESETS_JSON = "audio_presets_json"
        private const val DEFAULT_ANIS_FM_TEMPLATE =
            "http://radio.anisfm.vip/live/it/1?token=CAXTJO0SND"

        private val AMOS_CHANNELS = listOf(
            "One",
            "One 2",
            "Sport 1",
            "Sport 2",
            "Sport 3",
            "Sport 4",
            "Sport 6",
            "5 Sport",
            "5 Stars",
            "5 Plus",
            "5 Live",
            "5 Gold"
        )
    }
}
