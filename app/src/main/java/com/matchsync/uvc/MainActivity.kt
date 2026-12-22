package com.matchsync.uvc

import android.Manifest
import android.app.PictureInPictureParams
import android.content.ClipboardManager
import android.content.Context
import android.content.Intent
import android.content.pm.PackageManager
import android.content.res.Configuration
import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.graphics.Color
import android.graphics.ImageFormat
import android.graphics.Rect
import android.graphics.YuvImage
import android.hardware.usb.UsbDevice
import android.hardware.usb.UsbManager
import android.net.Uri
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.util.Log
import android.util.Rational
import android.view.SurfaceHolder
import android.view.View
import android.widget.AdapterView
import android.widget.ArrayAdapter
import android.widget.SeekBar
import android.widget.Toast
import androidx.activity.result.contract.ActivityResultContracts
import androidx.annotation.OptIn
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
    private var activeVideoWidth = 1920
    private var activeVideoHeight = 1080
    private var activeVideoFps = 30

    private var reusableNv21Buffer = ByteArray(0)
    private val jpegOutputStream = ByteArrayOutputStream(256 * 1024)

    private val ringBuffer = MjpegRingBuffer(
        windowMs = MAX_TIMESHIFT_MS,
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
    private var currentVolumePercent: Int = 100
    private var isAudioManuallyPaused: Boolean = false
    private var audioRetryCount: Int = 0
    private var isAudioPanelVisible = false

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
            binding.tvVideoStatus.text = "Camera permission is required for USB UVC capture"
        }
    }

    private val openM3uDocumentLauncher = registerForActivityResult(
        ActivityResultContracts.OpenDocument()
    ) { uri: Uri? ->
        if (uri != null) {
            loadM3uFromUri(uri)
        }
    }

    private val hideOverlayRunnable = Runnable {
        if (!isAudioPanelVisible && !isInPictureInPictureMode) {
            setOverlayVisible(false)
        }
    }

    private val audioRetryRunnable = Runnable {
        if (!isFinishing && !isDestroyed &&
            currentAudioUrl.isNotBlank() &&
            !isAudioManuallyPaused
        ) {
            connectAudioStream(currentAudioUrl, autoPlay = true, channelName = currentChannelName)
        }
    }

    private val timeshiftLoopRunnable = object : Runnable {
        override fun run() {
            if (!isFinishing && !isDestroyed) {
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

        configureFullscreen()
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
            (player.playbackState == Player.STATE_IDLE ||
                player.playbackState == Player.STATE_ENDED ||
                player.playerError != null)
        ) {
            audioRetryCount = 0
            connectAudioStream(currentAudioUrl, autoPlay = true, channelName = currentChannelName)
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
            cameraHelper?.setFrameCallback(null, 0)
            cameraHelper?.releaseAll()
        } catch (_: Exception) {
        }
        cameraHelper = null
        isBufferingActive = false
        ringBuffer.clear()

        exoPlayer?.release()
        exoPlayer = null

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

                        if (this@MainActivity.isSurfaceReady) {
                            addSurface(binding.uvcSurfaceView.holder.surface, false)
                        }

                        setFrameCallback(uvcFrameCallback, UVCCamera.PIXEL_FORMAT_NV21)

                        runOnUiThread {
                            binding.uvcSurfaceView.setAspectRatio(
                                this@MainActivity.activeVideoWidth,
                                this@MainActivity.activeVideoHeight
                            )
                            binding.tvVideoStatus.visibility = View.GONE
                            binding.tvCaptureInfo.text =
                                "UVC: ${this@MainActivity.activeVideoWidth}x${this@MainActivity.activeVideoHeight} MJPEG @ ${this@MainActivity.activeVideoFps}fps"
                        }
                    } catch (e: Exception) {
                        this@MainActivity.isCameraOpened = false
                        runOnUiThread {
                            binding.tvVideoStatus.visibility = View.VISIBLE
                            binding.tvVideoStatus.text = "UVC Error: ${e.message}"
                        }
                    }
                }

                override fun onCameraClose(device: UsbDevice) {
                    this@MainActivity.isCameraOpened = false
                    try {
                        setFrameCallback(null, 0)
                        if (this@MainActivity.isSurfaceReady) {
                            removeSurface(binding.uvcSurfaceView.holder.surface)
                        }
                    } catch (_: Exception) {
                    }
                    runOnUiThread {
                        binding.tvCaptureInfo.text = "UVC: Closed"
                    }
                }

                override fun onDeviceClose(device: UsbDevice) {
                    this@MainActivity.isCameraOpened = false
                }

                override fun onDetach(device: UsbDevice) {
                    this@MainActivity.isCameraOpened = false
                    runOnUiThread {
                        binding.tvCaptureInfo.text = "UVC: Disconnected"
                        binding.tvVideoStatus.visibility = View.VISIBLE
                        binding.tvVideoStatus.text =
                            "Connect USB HDMI Capture Card (1080p MJPEG)..."
                    }
                }

                override fun onCancel(device: UsbDevice) {
                    runOnUiThread {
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

            val chosenFps = when {
                30 in fpsOptions -> 30
                60 in fpsOptions -> 60
                else -> fpsOptions.maxOrNull() ?: 30
            }

            val score = when (chosenFps) {
                30 -> 10_030
                60 -> 10_060
                else -> chosenFps
            }

            if (score > bestScore) {
                bestScore = score
                candidate.fps = chosenFps
                bestSize = candidate
            }
        }
        return bestSize
    }

    private val uvcFrameCallback = IFrameCallback { frameBuffer: ByteBuffer ->
        if (!isBufferingActive) return@IFrameCallback

        val remaining = frameBuffer.remaining()
        if (remaining <= 0) return@IFrameCallback

        if (!isEncodingFrame.compareAndSet(false, true)) return@IFrameCallback

        val timestampMs = System.currentTimeMillis()
        val width = activeVideoWidth
        val height = activeVideoHeight

        if (reusableNv21Buffer.size != remaining) {
            reusableNv21Buffer = ByteArray(remaining)
        }
        frameBuffer.get(reusableNv21Buffer, 0, remaining)
        val frameCopy = reusableNv21Buffer.copyOf(remaining)

        frameEncoderExecutor.execute {
            try {
                if (!isBufferingActive) return@execute
                val jpegBytes = if (frameCopy.size >= 2 &&
                    frameCopy[0] == 0xFF.toByte() &&
                    frameCopy[1] == 0xD8.toByte()
                ) {
                    frameCopy
                } else {
                    val expectedNv21Size = width * height * 3 / 2
                    if (frameCopy.size < expectedNv21Size) return@execute
                    jpegOutputStream.reset()
                    val yuvImage = YuvImage(frameCopy, ImageFormat.NV21, width, height, null)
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
            cameraHelper?.selectDevice(device)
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

    private fun toggleVideoPauseResume() {
        if (!isCameraOpened && ringBuffer.isEmpty()) {
            Toast.makeText(this, "No active UVC video frames yet", Toast.LENGTH_SHORT).show()
            return
        }

        if (!isVideoPaused) {
            isBufferingActive = true
            isVideoPaused = true
            hasPausedFrameRendered = false
            pausedTargetTimestampMs = System.currentTimeMillis() - timeshiftOffsetMs
            if (timeshiftOffsetMs == 0L) {
                timeshiftOffsetMs = 100L
            }
            renderTimeshiftFrameAt(pausedTargetTimestampMs)
        } else {
            val computedOffset = (System.currentTimeMillis() - pausedTargetTimestampMs)
                .coerceIn(0L, MAX_TIMESHIFT_MS)
            isVideoPaused = false
            timeshiftOffsetMs = computedOffset
            if (timeshiftOffsetMs <= 150L) {
                goLive()
            }
        }
        updateDvrControlsUi()
        updateTelemetryUi()
        scheduleOverlayAutoHide()
    }

    private fun adjustTimeshiftBy(deltaMs: Long) {
        if (!isCameraOpened && ringBuffer.isEmpty()) {
            Toast.makeText(this, "Connect USB capture card first", Toast.LENGTH_SHORT).show()
            return
        }

        if (deltaMs < 0L) {
            isBufferingActive = true
        } else if (!isBufferingActive && !isVideoPaused) {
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
            renderTimeshiftFrameAt(pausedTargetTimestampMs)
        } else {
            val newOffset = (timeshiftOffsetMs - deltaMs).coerceIn(0L, maxAllowedOffset)
            if (newOffset <= 100L) {
                goLive()
            } else {
                timeshiftOffsetMs = newOffset
                renderTimeshiftFrameAt(System.currentTimeMillis() - timeshiftOffsetMs)
            }
        }

        updateDvrControlsUi()
        updateTelemetryUi()
        scheduleOverlayAutoHide()
    }

    private fun goLive() {
        isVideoPaused = false
        hasPausedFrameRendered = false
        timeshiftOffsetMs = 0L
        isBufferingActive = false
        ringBuffer.clear()
        binding.timeshiftImageView.setImageBitmap(null)
        binding.timeshiftImageView.visibility = View.GONE
        updateDvrControlsUi()
        updateTelemetryUi()
        scheduleOverlayAutoHide()
    }

    private fun renderTimeshiftFrameAt(targetTimestampMs: Long) {
        val frame = ringBuffer.getFrameAt(targetTimestampMs) ?: return
        if (!isDecodingDisplayFrame.compareAndSet(false, true)) return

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
        val usedMb = ringBuffer.totalBytes() / (1024.0 * 1024.0)
        binding.tvBufferInfo.text = String.format(
            Locale.US,
            "DVR RAM: %.1fs (%.0f MB)",
            durationSec,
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
                volume = currentVolumePercent / 100f
                addListener(object : Player.Listener {
                    override fun onPlaybackStateChanged(playbackState: Int) {
                        updateAudioStatusUi()
                    }

                    override fun onIsPlayingChanged(isPlaying: Boolean) {
                        if (isPlaying) {
                            audioRetryCount = 0
                        }
                        updateAudioStatusUi()
                    }

                    override fun onPlayerError(error: PlaybackException) {
                        Log.w(TAG, "ExoPlayer error: ${error.errorCodeName}", error)
                        binding.btnAudioPlayPause.text = "Play"
                        if (currentAudioUrl.isNotBlank() &&
                            !isAudioManuallyPaused &&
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
                    }
                })
            }
    }

    private fun connectAudioInput(
        rawInput: String,
        autoPlay: Boolean = true,
        channelName: String = ""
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
        audioRetryCount = 0

        if (normalized.substringBefore("?").endsWith(".m3u", ignoreCase = true)) {
            fetchAndParseRemoteM3u(normalized)
        } else {
            connectAudioStream(normalized, autoPlay, channelName)
        }
    }

    private fun normalizeStreamInput(raw: String): String {
        val trimmed = raw.trim().trimEnd('#').trim()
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
        channelName: String = ""
    ) {
        val player = exoPlayer ?: return
        val cleanUrl = url.trim().trimEnd('#').trim()
        if (cleanUrl.isBlank()) return

        mainHandler.removeCallbacks(audioRetryRunnable)
        currentAudioUrl = cleanUrl
        currentChannelName = channelName.trim()
        if (autoPlay) {
            isAudioManuallyPaused = false
        }

        prefs.edit()
            .putString(KEY_LAST_URL, cleanUrl)
            .putString(KEY_LAST_CHANNEL_NAME, currentChannelName)
            .apply()

        val labelSuffix = if (currentChannelName.isNotEmpty()) " ($currentChannelName)" else ""
        binding.tvAudioStatus.text = "Audio: Connecting$labelSuffix..."
        binding.tvAudioStatus.setTextColor(Color.parseColor("#FFE082"))

        val mediaItem = MediaItem.fromUri(cleanUrl)
        player.setMediaItem(mediaItem)
        player.prepare()
        player.playWhenReady = autoPlay
        updateAudioStatusUi()
    }

    private fun toggleAudioPlayPause() {
        val player = exoPlayer ?: return
        if (currentAudioUrl.isBlank()) {
            val fieldUrl = binding.etStreamUrl.text.toString().trim()
            if (fieldUrl.isNotBlank()) {
                connectAudioInput(fieldUrl, autoPlay = true)
            } else {
                setAudioPanelVisible(true)
                Toast.makeText(
                    this,
                    "Enter or pick an audio stream first",
                    Toast.LENGTH_SHORT
                ).show()
            }
            return
        }

        if (player.isPlaying) {
            isAudioManuallyPaused = true
            mainHandler.removeCallbacks(audioRetryRunnable)
            player.pause()
        } else {
            isAudioManuallyPaused = false
            audioRetryCount = 0
            if (player.playbackState == Player.STATE_IDLE ||
                player.playbackState == Player.STATE_ENDED ||
                player.playerError != null
            ) {
                connectAudioStream(currentAudioUrl, autoPlay = true, channelName = currentChannelName)
            } else {
                player.play()
            }
        }
        updateAudioStatusUi()
        scheduleOverlayAutoHide()
    }

    private fun reconnectAudio() {
        val url = currentAudioUrl.ifBlank {
            normalizeStreamInput(binding.etStreamUrl.text.toString())
        }
        if (url.isNotBlank()) {
            isAudioManuallyPaused = false
            audioRetryCount = 0
            connectAudioStream(url, autoPlay = true, channelName = currentChannelName)
        } else {
            Toast.makeText(this, "No audio URL to reconnect", Toast.LENGTH_SHORT).show()
        }
        scheduleOverlayAutoHide()
    }

    private fun updateAudioStatusUi() {
        val player = exoPlayer
        val nameLabel = if (currentChannelName.isNotEmpty()) " ($currentChannelName)" else ""

        if (player == null) {
            binding.tvAudioStatus.text = "Audio: Stopped"
            binding.btnAudioPlayPause.text = "Play"
            return
        }

        when {
            player.playerError != null -> {
                binding.btnAudioPlayPause.text = "Play"
            }

            player.playbackState == Player.STATE_BUFFERING -> {
                binding.tvAudioStatus.text = "Audio: Buffering$nameLabel..."
                binding.tvAudioStatus.setTextColor(Color.parseColor("#FFE082"))
                binding.btnAudioPlayPause.text = if (player.playWhenReady) "Pause" else "Play"
            }

            player.isPlaying -> {
                binding.tvAudioStatus.text = "Audio: Live$nameLabel"
                binding.tvAudioStatus.setTextColor(Color.parseColor("#A5D6A7"))
                binding.btnAudioPlayPause.text = "Pause"
            }

            player.playbackState == Player.STATE_READY -> {
                binding.tvAudioStatus.text = "Audio: Paused$nameLabel"
                binding.tvAudioStatus.setTextColor(Color.parseColor("#B0BEC5"))
                binding.btnAudioPlayPause.text = "Play"
            }

            else -> {
                binding.tvAudioStatus.text = "Audio: Stopped"
                binding.tvAudioStatus.setTextColor(Color.parseColor("#B0BEC5"))
                binding.btnAudioPlayPause.text = "Play"
            }
        }
    }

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
                    "Failed to read M3U file: ${err.message ?: "Unreadable file"}",
                    Toast.LENGTH_LONG
                ).show()
            }.onSuccess { content ->
                if (content.isBlank()) {
                    Toast.makeText(
                        this@MainActivity,
                        "Selected M3U/M3U8 file is empty",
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
                    "No playable HTTP stream URLs found in M3U file",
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
        connectAudioStream(firstChannel.url, autoPlay = true, channelName = firstChannel.name)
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
        val savedVolume = prefs.getInt(KEY_AUDIO_VOLUME, 100).coerceIn(0, 100)
        currentVolumePercent = savedVolume
        binding.seekAudioVolume.progress = currentVolumePercent
        exoPlayer?.volume = currentVolumePercent / 100f

        // Restore saved audio presets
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

        // Restore last imported M3U channel list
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

        // Restore last played URL & channel name
        val savedUrl = prefs.getString(KEY_LAST_URL, "")?.trim()?.trimEnd('#')?.trim().orEmpty()
        val savedChannelName = prefs.getString(KEY_LAST_CHANNEL_NAME, "")?.trim().orEmpty()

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
        refreshPresetsSpinner(selectIndex = targetIndex + 1)
        Toast.makeText(this, "Saved preset: $name", Toast.LENGTH_SHORT).show()
    }

    private fun deleteSelectedPreset() {
        val spinnerPos = binding.spinnerPresets.selectedItemPosition
        val presetIdx = spinnerPos - 1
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

        binding.btnPip.setOnClickListener { enterPipModeIfSupported() }
        binding.btnAudioPlayPause.setOnClickListener { toggleAudioPlayPause() }
        binding.btnAudioReconnect.setOnClickListener { reconnectAudio() }
        binding.btnToggleAudioPanel.setOnClickListener {
            setAudioPanelVisible(!isAudioPanelVisible)
        }

        binding.seekAudioVolume.setOnSeekBarChangeListener(object :
            SeekBar.OnSeekBarChangeListener {
            override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                currentVolumePercent = progress
                exoPlayer?.volume = progress / 100f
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
                    val presetIdx = position - 1
                    if (presetIdx in presets.indices) {
                        val preset = presets[presetIdx]
                        binding.etStreamUrl.setText(preset.url)
                        connectAudioInput(preset.url, autoPlay = true, channelName = preset.name)
                        Toast.makeText(
                            this@MainActivity,
                            "Switched to: ${preset.name}",
                            Toast.LENGTH_SHORT
                        ).show()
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
                            channelName = channel.name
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
                if (isCameraOpened || !ringBuffer.isEmpty()) {
                    isBufferingActive = true
                }
                mainHandler.removeCallbacks(hideOverlayRunnable)
            }

            override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                if (!fromUser) return
                if (!isCameraOpened && ringBuffer.isEmpty()) return

                isBufferingActive = true
                val bufferedDuration = ringBuffer.availableDurationMs()
                val maxAllowed = if (bufferedDuration >= MIN_TIMESHIFT_MS) {
                    bufferedDuration.coerceIn(0L, MAX_TIMESHIFT_MS)
                } else {
                    MAX_TIMESHIFT_MS
                }
                val requestedOffsetMs = ((300 - progress) * 100L).coerceIn(0L, maxAllowed)

                if (requestedOffsetMs <= 100L && !isVideoPaused) {
                    timeshiftOffsetMs = 0L
                    binding.timeshiftImageView.visibility = View.GONE
                } else {
                    timeshiftOffsetMs = requestedOffsetMs
                    val targetTs = System.currentTimeMillis() - requestedOffsetMs
                    if (isVideoPaused) {
                        pausedTargetTimestampMs = targetTs
                    }
                    renderTimeshiftFrameAt(targetTs)
                }
                updateDvrControlsUi()
                updateTelemetryUi()
            }

            override fun onStopTrackingTouch(seekBar: SeekBar?) {
                isUserScrubbingTimeshift = false
                if (timeshiftOffsetMs <= 100L && !isVideoPaused) {
                    goLive()
                } else {
                    scheduleOverlayAutoHide()
                }
            }
        })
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
        if (!isAudioPanelVisible && !isUserScrubbingTimeshift && !isInPictureInPictureMode) {
            mainHandler.postDelayed(hideOverlayRunnable, OVERLAY_AUTO_HIDE_MS)
        }
    }

    data class AudioPreset(val name: String, val url: String)
    data class M3uChannel(val name: String, val url: String)
    data class MjpegFrame(val timestampMs: Long, val jpegBytes: ByteArray)

    class MjpegRingBuffer(
        windowMs: Long,
        private val maxMemoryBytes: Long
    ) {
        private val clampedWindowMs = windowMs.coerceIn(1_000L, 30_000L)
        private val lock = Any()
        private val frames = ArrayDeque<MjpegFrame>(1024)
        private var currentBytes: Long = 0L

        fun push(jpegBytes: ByteArray, timestampMs: Long) {
            synchronized(lock) {
                frames.addLast(MjpegFrame(timestampMs, jpegBytes))
                currentBytes += jpegBytes.size

                while (frames.size > 1 &&
                    ((timestampMs - frames.first().timestampMs > clampedWindowMs) ||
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
                    .coerceIn(0L, clampedWindowMs)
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

            for (line in lines) {
                if (line.startsWith("#EXTINF:", ignoreCase = true)) {
                    val afterComma = line.substringAfterLast(',', "").trim()
                    val tvgName = TVG_NAME_REGEX.find(line)?.groupValues?.getOrNull(1)?.trim().orEmpty()
                    pendingTitle = when {
                        afterComma.isNotEmpty() -> afterComma
                        tvgName.isNotEmpty() -> tvgName
                        else -> null
                    }
                } else if (line.startsWith("#")) {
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
                        continue
                    }
                    val title = pendingTitle?.takeIf { it.isNotEmpty() } ?: "Channel ${result.size + 1}"
                    result.add(M3uChannel(title, cleanUrl))
                    pendingTitle = null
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
        private const val JPEG_QUALITY = 80
        private const val TIMESHIFT_RENDER_INTERVAL_MS = 33L
        private const val OVERLAY_AUTO_HIDE_MS = 5_000L
        private const val AUDIO_RETRY_DELAY_MS = 1_500L
        private const val MAX_AUDIO_RETRIES = 3

        private const val PREFS_NAME = "matchsync_prefs"
        private const val KEY_LAST_URL = "last_audio_url"
        private const val KEY_LAST_CHANNEL_NAME = "last_channel_name"
        private const val KEY_M3U_CHANNELS_JSON = "last_m3u_channels_json"
        private const val KEY_AUDIO_VOLUME = "audio_volume_percent"
        private const val KEY_PRESETS_JSON = "audio_presets_json"
        private const val DEFAULT_ANIS_FM_TEMPLATE =
            "http://radio.anisfm.vip/live/it/1?token=CAXTJO0SND"
    }
}
