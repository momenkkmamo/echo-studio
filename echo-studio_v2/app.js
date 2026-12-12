/* ============================================================
   ECHO STUDIO — real Web Audio processing engine
   One graph builder is used for BOTH live preview and offline
   export, so what you hear is exactly what you download.
   ============================================================ */
'use strict';

const $  = (s, r = document) => r.querySelector(s);
const $$ = (s, r = document) => Array.from(r.querySelectorAll(s));

/* ---------------- state ---------------- */
const DEFAULTS = {
  car:        { on: false, intensity: 50, wet: 45, bass: 40 },
  bass:       { on: false, intensity: 55, freq: 120 },
  cassette:   { on: false, intensity: 50, wow: 40 },
  radio:      { on: false, intensity: 55, mono: true },
  hall:       { on: false, intensity: 50, decay: 55, wet: 40 },
  underwater: { on: false, intensity: 55 },
  slow:       { on: false, speed: 80 }
};
const S = JSON.parse(JSON.stringify(DEFAULTS));
S.bypass = false;

/* ---------------- presets (separate from the 7 effects) ----------------
   A preset is a whole processing chain, not a stackable effect, so only
   one can be active at a time. 'none' = no preset. */
const PRESET_DEFAULTS = {
  el3: {
    eq1Freq: 200, eq1Gain: 0, eq1Q: 1,
    eq2Freq: 3000, eq2Gain: 0, eq2Q: 1,
    deess: 100, denoise: 3, compGain: 2, amp: 0, limit: 100
  },
  echo: { delay: 350, feedback: 35, wet: 40, dry: 80, reverb: 30 }
};
S.preset = 'none';
S.el3 = JSON.parse(JSON.stringify(PRESET_DEFAULTS.el3));
S.echo = JSON.parse(JSON.stringify(PRESET_DEFAULTS.echo));

let actx = null;          // live AudioContext
let buffer = null;        // decoded AudioBuffer
let graph = null;         // live graph
let srcNode = null;       // live source
let masterGain = null;
let isPlaying = false;
let startCtxTime = 0;     // ctx time when playback started
let startOffset = 0;      // buffer offset at start
let rafId = null;
let peaks = null;         // waveform peaks
let lastExportUrl = null;
let lastExportName = '';

/* ---------------- helpers ---------------- */
function fmtTime(t) {
  if (!isFinite(t) || t < 0) t = 0;
  const m = Math.floor(t / 60);
  const s = Math.floor(t % 60);
  return m + ':' + String(s).padStart(2, '0');
}
function fmtBytes(b) {
  if (b < 1024) return b + ' B';
  if (b < 1048576) return (b / 1024).toFixed(1) + ' KB';
  return (b / 1048576).toFixed(1) + ' MB';
}
function clamp(v, a, b) { return Math.min(b, Math.max(a, v)); }

let toastTimer = null;
function toast(msg, kind) {
  const el = $('#toast');
  el.textContent = msg;
  el.className = 'toast show' + (kind ? ' ' + kind : '');
  el.hidden = false;
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => {
    el.classList.remove('show');
    setTimeout(() => { el.hidden = true; }, 300);
  }, 3600);
}
function showOverlay(text) {
  $('#overlayText').textContent = text || 'Working…';
  $('#overlay').hidden = false;
}
function hideOverlay() { $('#overlay').hidden = true; }

/* ---------------- impulse / noise ---------------- */
function makeImpulse(ctx, seconds, decayPow) {
  const rate = ctx.sampleRate;
  const len = Math.max(1, Math.floor(rate * seconds));
  const buf = ctx.createBuffer(2, len, rate);
  for (let ch = 0; ch < 2; ch++) {
    const d = buf.getChannelData(ch);
    for (let i = 0; i < len; i++) {
      const t = i / len;
      // early reflections + exponential tail
      const env = Math.pow(1 - t, decayPow);
      d[i] = (Math.random() * 2 - 1) * env;
    }
  }
  return buf;
}
function makeNoise(ctx, seconds) {
  const rate = ctx.sampleRate;
  const len = Math.floor(rate * seconds);
  const buf = ctx.createBuffer(1, len, rate);
  const d = buf.getChannelData(0);
  for (let i = 0; i < len; i++) d[i] = Math.random() * 2 - 1;
  return buf;
}
function makeCurve(amount, kind) {
  // amount 0..1
  const n = 1024;
  const curve = new Float32Array(n);
  const k = kind === 'hard' ? 1 + amount * 40 : 1 + amount * 12;
  for (let i = 0; i < n; i++) {
    const x = (i * 2) / n - 1;
    curve[i] = kind === 'hard'
      ? Math.tanh(x * k) / Math.tanh(k)
      : Math.tanh(x * k) * 0.9;
  }
  return curve;
}

/* ============================================================
   GRAPH BUILDER — identical for live + offline
   ============================================================ */
function createGraph(ctx, buf, state, destination) {
  const g   = (v = 1) => { const n = ctx.createGain(); n.gain.value = v; return n; };
  const bq  = (type, f, q = 1) => { const n = ctx.createBiquadFilter(); n.type = type; n.frequency.value = f; n.Q.value = q; return n; };
  const dly = (t) => { const n = ctx.createDelay(3); n.delayTime.value = t; return n; };

  const rate = state.slow.on ? state.slow.speed / 100 : 1;

  /* ---- BASS BOOST ---- */
  const bassShelf = bq('lowshelf', state.bass.freq);
  const bassPeak  = bq('peaking', state.bass.freq * 0.7, 1.1);
  const head = bassShelf;
  bassShelf.connect(bassPeak);

  /* ---- CAR ECHO (wet/dry) ---- */
  const carIn = g(1), carOut = g(1), carDry = g(1), carWet = g(0), carWet2 = g(0);
  const carD1 = dly(0.09), carD2 = dly(0.15), carFb = g(0.3);
  const carLP = bq('lowpass', 3000), carBass = bq('lowshelf', 180);
  bassPeak.connect(carIn);
  carIn.connect(carBass); carBass.connect(carDry); carDry.connect(carOut);
  carIn.connect(carD1); carD1.connect(carLP);
  carLP.connect(carFb); carFb.connect(carD1);
  carLP.connect(carWet); carWet.connect(carOut);
  carIn.connect(carD2); carD2.connect(carWet2); carWet2.connect(carOut);

  /* ---- OLD CASSETTE ---- */
  const casIn = g(1), casOut = g(1), casDry = g(1), casWet = g(0);
  const casHP = bq('highpass', 90), casLP = bq('lowpass', 6500);
  const casShape = ctx.createWaveShaper();
  casShape.curve = makeCurve(0.5, 'soft');
  casShape.oversample = '2x';
  const casWow = dly(0.02);
  const casWowLfo = ctx.createOscillator();
  const casWowDepth = g(0.0015);
  casWowLfo.frequency.value = 0.7;
  casWowLfo.connect(casWowDepth); casWowDepth.connect(casWow.delayTime);
  const casFlutLfo = ctx.createOscillator();
  const casFlutDepth = g(0.0004);
  casFlutLfo.frequency.value = 6.2;
  casFlutLfo.connect(casFlutDepth); casFlutDepth.connect(casWow.delayTime);
  const casHiss = ctx.createBufferSource();
  casHiss.buffer = makeNoise(ctx, 2);
  casHiss.loop = true;
  const casHissGain = g(0);
  const casHissHP = bq('highpass', 2000);
  casHiss.connect(casHissHP); casHissHP.connect(casHissGain); casHissGain.connect(casOut);

  carOut.connect(casIn);
  casIn.connect(casWow); casWow.connect(casHP); casHP.connect(casShape);
  casShape.connect(casLP); casLP.connect(casWet); casWet.connect(casOut);
  casIn.connect(casDry); casDry.connect(casOut);

  /* ---- RADIO ---- */
  const radIn = g(1), radOut = g(1), radDry = g(1), radWet = g(0);
  const radHP = bq('highpass', 380), radLP = bq('lowpass', 3200);
  const radPeak = bq('peaking', 1600, 1.4);
  const radShape = ctx.createWaveShaper();
  radShape.curve = makeCurve(0.6, 'hard');
  radShape.oversample = '2x';
  const radMono = g(1);
  radMono.channelCount = 1;
  radMono.channelCountMode = 'explicit';
  radMono.channelInterpretation = 'speakers';
  const radStereo = g(1);
  radStereo.channelCount = 2;
  radStereo.channelCountMode = 'explicit';

  casOut.connect(radIn);
  radIn.connect(radHP); radHP.connect(radLP); radLP.connect(radPeak);
  radPeak.connect(radShape); radShape.connect(radMono); radMono.connect(radStereo);
  radStereo.connect(radWet); radWet.connect(radOut);
  radIn.connect(radDry); radDry.connect(radOut);

  /* ---- BIG HALL ---- */
  const hallIn = g(1), hallOut = g(1), hallDry = g(1), hallWet = g(0);
  const conv = ctx.createConvolver();
  conv.normalize = true;
  conv.buffer = makeImpulse(ctx, 1.2 + (state.hall.decay / 100) * 3.4, 2.2 + (1 - state.hall.decay / 100) * 2.5);
  const hallPre = dly(0.02);
  const hallHP = bq('highpass', 180);
  radOut.connect(hallIn);
  hallIn.connect(hallPre); hallPre.connect(conv); conv.connect(hallHP);
  hallHP.connect(hallWet); hallWet.connect(hallOut);
  hallIn.connect(hallDry); hallDry.connect(hallOut);

  /* ---- UNDERWATER ---- */
  const uwIn = g(1), uwOut = g(1), uwDry = g(1), uwWet = g(0);
  const uwLP = bq('lowpass', 900, 0.9);
  const uwMod = dly(0.012);
  const uwLfo = ctx.createOscillator();
  const uwDepth = g(0.004);
  uwLfo.frequency.value = 0.35;
  uwLfo.connect(uwDepth); uwDepth.connect(uwMod.delayTime);
  const uwBody = bq('peaking', 320, 1.2);
  hallOut.connect(uwIn);
  uwIn.connect(uwMod); uwMod.connect(uwLP); uwLP.connect(uwBody);
  uwBody.connect(uwWet); uwWet.connect(uwOut);
  uwIn.connect(uwDry); uwDry.connect(uwOut);

  /* ============================================================
     PRESET STAGE — sits between the 7 effects and the master.
     Both preset chains are always built; a gain gate selects one,
     so switching presets is instant and needs no graph rebuild.
     ============================================================ */
  const presetIn = g(1), presetOut = g(1);
  uwOut.connect(presetIn);
  // dry path used when no preset is selected
  const presetDry = g(1);
  presetIn.connect(presetDry); presetDry.connect(presetOut);

  /* ---- PRESET 1: EL3A4RY | عشري ----
     EQ → EQ → DeEsser → DeNoise → Compressor → Amplify → Hard Limiter */
  const el3In = g(0);
  presetIn.connect(el3In);

  // 1 + 2: parametric equalizers (fully adjustable)
  const eq1 = bq('peaking', state.el3.eq1Freq, state.el3.eq1Q);
  const eq2 = bq('peaking', state.el3.eq2Freq, state.el3.eq2Q);

  // 3: de-esser — 6000 Hz, threshold -12 dB, max reduction 8 dB
  const deessShelf = bq('highshelf', 6000);
  const deessComp = ctx.createDynamicsCompressor();
  deessComp.threshold.value = -12;
  deessComp.knee.value = 6;
  deessComp.ratio.value = 4;
  deessComp.attack.value = 0.001;
  deessComp.release.value = 0.05;

  // 4: de-noise — amount 3% (gentle rumble/low-end cleanup)
  const denoiseHP = bq('highpass', 80);
  const denoiseShelf = bq('lowshelf', 120);

  // 5: single-band compressor — -20 dB, 4:1, 5 ms, 100 ms, +2 dB out
  const comp = ctx.createDynamicsCompressor();
  comp.threshold.value = -20;
  comp.knee.value = 6;
  comp.ratio.value = 4;
  comp.attack.value = 0.005;
  comp.release.value = 0.1;
  const compOut = g(1);

  // 6: amplify — 0 dB
  const amp = g(1);

  // 7: hard limiter — max amplitude -4 dB, 0 dB input boost, 7 ms look-ahead, 100 ms release
  const limiter2 = ctx.createDynamicsCompressor();
  limiter2.threshold.value = -4;
  limiter2.knee.value = 0;
  limiter2.ratio.value = 20;
  limiter2.attack.value = 0.007;
  limiter2.release.value = 0.1;
  // true brickwall: hard clip at the ceiling so nothing exceeds it
  const clip2 = ctx.createWaveShaper();
  clip2.oversample = '4x';
  const el3Out = g(1);

  el3In.connect(eq1); eq1.connect(eq2);
  eq2.connect(deessShelf); deessShelf.connect(deessComp);
  deessComp.connect(denoiseHP); denoiseHP.connect(denoiseShelf);
  denoiseShelf.connect(comp); comp.connect(compOut);
  compOut.connect(amp); amp.connect(limiter2); limiter2.connect(clip2); clip2.connect(el3Out);
  el3Out.connect(presetOut);

  /* ---- PRESET 2: PURE ECHO | صدى فقط ----
     Echo + reverb ONLY. No EQ, no compression, no bass boost, no distortion. */
  const echoIn = g(0);
  presetIn.connect(echoIn);
  const echoDry = g(1), echoWet = g(0);
  const echoDelay = dly(0.35);
  const echoFb = g(0.35);
  const echoLP = bq('lowpass', 7000);
  const echoConv = ctx.createConvolver();
  echoConv.normalize = true;
  echoConv.buffer = makeImpulse(ctx, 2.4, 2.6);
  const echoRevWet = g(0);
  const echoOut = g(1);

  echoIn.connect(echoDry); echoDry.connect(echoOut);
  echoIn.connect(echoDelay); echoDelay.connect(echoLP);
  echoLP.connect(echoFb); echoFb.connect(echoDelay);
  echoLP.connect(echoWet); echoWet.connect(echoOut);
  echoIn.connect(echoConv); echoConv.connect(echoRevWet); echoRevWet.connect(echoOut);
  echoOut.connect(presetOut);

  /* ---- MASTER: soft limiter so boosted effects never clip ---- */
  const master = g(1);
  presetOut.connect(master);
  const limiter = ctx.createDynamicsCompressor();
  limiter.threshold.value = -6;
  limiter.knee.value = 8;
  limiter.ratio.value = 16;
  limiter.attack.value = 0.002;
  limiter.release.value = 0.2;
  const outTrim = g(0.8);
  master.connect(limiter);
  limiter.connect(outTrim);
  outTrim.connect(destination);

  /* ---- start continuous sources ---- */
  const t0 = ctx.currentTime;
  try { casWowLfo.start(t0); } catch (e) {}
  try { casFlutLfo.start(t0); } catch (e) {}
  try { uwLfo.start(t0); } catch (e) {}
  try { casHiss.start(t0); } catch (e) {}

  /* ---- apply all params ---- */
  function apply() {
    const B = state.bypass;
    const on = (k) => !B && state[k].on;

    // bass
    const bOn = on('bass');
    const bAmt = state.bass.intensity / 100;
    bassShelf.frequency.value = state.bass.freq;
    bassPeak.frequency.value = state.bass.freq * 0.7;
    bassShelf.gain.value = bOn ? bAmt * 11 : 0;
    bassPeak.gain.value  = bOn ? bAmt * 5 : 0;

    // car
    const cOn = on('car');
    const cw = cOn ? state.car.wet / 100 : 0;
    const ci = state.car.intensity / 100;
    carDry.gain.value  = 1 - cw * 0.55;
    carWet.gain.value  = cw * (0.45 + ci * 0.55);
    carWet2.gain.value = cw * 0.32;
    carD1.delayTime.value = 0.07 + ci * 0.06;
    carD2.delayTime.value = 0.13 + ci * 0.09;
    carFb.gain.value = 0.12 + ci * 0.42;
    carLP.frequency.value = 2200 + (1 - ci) * 2600;
    carBass.gain.value = cOn ? (state.car.bass / 100) * 7 : 0;

    // cassette
    const kOn = on('cassette');
    const ki = state.cassette.intensity / 100;
    casDry.gain.value = kOn ? 0.55 : 1;
    casWet.gain.value = kOn ? 0.75 : 0;
    casLP.frequency.value = 7000 - ki * 3200;
    casHP.frequency.value = 70 + ki * 90;
    casShape.curve = makeCurve(0.15 + ki * 0.75, 'soft');
    casHissGain.gain.value = kOn ? 0.004 + ki * 0.02 : 0;
    const wowAmt = state.cassette.wow / 100;
    casWowDepth.gain.value = kOn ? 0.0006 + wowAmt * 0.0022 : 0;
    casFlutDepth.gain.value = kOn ? 0.0001 + wowAmt * 0.0006 : 0;

    // radio
    const rOn = on('radio');
    const ri = state.radio.intensity / 100;
    radDry.gain.value = rOn ? 0.12 : 1;
    radWet.gain.value = rOn ? 0.95 : 0;
    radHP.frequency.value = 300 + ri * 260;
    radLP.frequency.value = 4200 - ri * 1900;
    radPeak.gain.value = rOn ? 4 + ri * 8 : 0;
    radShape.curve = makeCurve(0.2 + ri * 0.8, 'hard');
    const mono = rOn && state.radio.mono;
    radMono.channelCount = mono ? 1 : 2;
    radStereo.channelCount = mono ? 2 : 2;

    // hall
    const hOn = on('hall');
    const hw = hOn ? state.hall.wet / 100 : 0;
    const hi = state.hall.intensity / 100;
    hallDry.gain.value = 1 - hw * 0.7;
    hallWet.gain.value = hw * (0.5 + hi * 0.9);
    hallHP.frequency.value = 160 + (1 - hi) * 260;

    // underwater
    const uOn = on('underwater');
    const ui = state.underwater.intensity / 100;
    uwDry.gain.value = uOn ? 0.15 : 1;
    uwWet.gain.value = uOn ? 0.95 : 0;
    uwLP.frequency.value = 1100 - ui * 700;
    uwLP.Q.value = 0.7 + ui * 1.6;
    uwDepth.gain.value = uOn ? 0.001 + ui * 0.005 : 0;
    uwBody.gain.value = uOn ? 3 + ui * 5 : 0;

    // ---- presets ----
    const P = B ? 'none' : state.preset;
    el3In.gain.value  = P === 'el3'  ? 1 : 0;
    echoIn.gain.value = P === 'echo' ? 1 : 0;
    presetDry.gain.value = P === 'none' ? 1 : 0;

    // EL3A4RY
    const E = state.el3;
    eq1.type = 'peaking'; eq1.frequency.value = E.eq1Freq; eq1.gain.value = E.eq1Gain; eq1.Q.value = E.eq1Q;
    eq2.type = 'peaking'; eq2.frequency.value = E.eq2Freq; eq2.gain.value = E.eq2Gain; eq2.Q.value = E.eq2Q;
    // de-esser: static shelf cut up to -8 dB + peak compressor at -12 dB
    deessShelf.frequency.value = 6000;
    deessShelf.gain.value = -(8 * (E.deess / 100));
    deessComp.threshold.value = -12;
    deessComp.ratio.value = 4;
    // de-noise: 3% default — highpass + gentle low shelf
    denoiseHP.frequency.value = 60 + (E.denoise / 100) * 120;
    denoiseShelf.gain.value = -(E.denoise / 100) * 6;
    // compressor + output gain
    comp.threshold.value = -20;
    comp.ratio.value = 4;
    comp.attack.value = 0.005;
    comp.release.value = 0.1;
    compOut.gain.value = Math.pow(10, E.compGain / 20);
    // amplify
    amp.gain.value = Math.pow(10, E.amp / 20);
    // hard limiter: max amplitude -4 dB scaled by the limit control
    limiter2.threshold.value = -4 * (E.limit / 100);
    limiter2.ratio.value = 20;
    limiter2.attack.value = 0.007;
    limiter2.release.value = 0.1;
    // rebuild the clip curve for the current ceiling
    const ceil = Math.pow(10, (-4 * (E.limit / 100)) / 20);
    const cn = 2048, cc = new Float32Array(cn);
    for (let i = 0; i < cn; i++) {
      const x = (i * 2) / cn - 1;
      cc[i] = Math.max(-ceil, Math.min(ceil, x));
    }
    clip2.curve = cc;

    // PURE ECHO
    const H = state.echo;
    echoDelay.delayTime.value = clamp(H.delay / 1000, 0.01, 2.5);
    echoFb.gain.value = clamp(H.feedback / 100, 0, 0.92);
    echoWet.gain.value = H.wet / 100;
    echoDry.gain.value = H.dry / 100;
    echoRevWet.gain.value = (H.reverb / 100) * 0.9;

    // slow
    const sRate = on('slow') ? state.slow.speed / 100 : 1;
    if (srcNode) {
      try { srcNode.playbackRate.value = sRate; } catch (e) {}
    }
  }

  return { head, apply, rate, master };
}

/* ============================================================
   WAVEFORM
   ============================================================ */
function computePeaks(buf, buckets) {
  const ch0 = buf.getChannelData(0);
  const ch1 = buf.numberOfChannels > 1 ? buf.getChannelData(1) : null;
  const step = Math.max(1, Math.floor(ch0.length / buckets));
  const out = new Float32Array(buckets);
  for (let i = 0; i < buckets; i++) {
    let max = 0;
    const start = i * step;
    const end = Math.min(ch0.length, start + step);
    for (let j = start; j < end; j += 4) {
      const v = Math.abs(ch0[j]) + (ch1 ? Math.abs(ch1[j]) : 0);
      if (v > max) max = v;
    }
    out[i] = max / (ch1 ? 2 : 1);
  }
  return out;
}

function drawWave(progress) {
  const canvas = $('#waveform');
  const wrap = canvas.parentElement;
  const dpr = Math.min(2, window.devicePixelRatio || 1);
  const w = wrap.clientWidth, h = wrap.clientHeight;
  if (canvas.width !== w * dpr || canvas.height !== h * dpr) {
    canvas.width = w * dpr; canvas.height = h * dpr;
  }
  const ctx = canvas.getContext('2d');
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.clearRect(0, 0, w, h);

  if (!peaks) return;
  const n = peaks.length;
  const barW = Math.max(1, w / n);
  const mid = h / 2;
  const playedX = (progress || 0) * w;

  for (let i = 0; i < n; i++) {
    const x = i * barW;
    const amp = Math.max(0.02, peaks[i]) * (h * 0.44);
    const played = x <= playedX;
    if (played) {
      const grd = ctx.createLinearGradient(0, mid - amp, 0, mid + amp);
      grd.addColorStop(0, '#D8B4FE');
      grd.addColorStop(0.5, '#A855F7');
      grd.addColorStop(1, '#7C3AED');
      ctx.fillStyle = grd;
    } else {
      ctx.fillStyle = 'rgba(168,85,247,0.28)';
    }
    ctx.fillRect(x, mid - amp, Math.max(1, barW - 1), amp * 2);
  }

  // playhead
  if (progress > 0) {
    ctx.fillStyle = 'rgba(255,255,255,0.85)';
    ctx.fillRect(playedX - 1, 0, 2, h);
  }
}

/* ============================================================
   PLAYBACK
   ============================================================ */
function ensureCtx() {
  if (!actx) {
    const AC = window.AudioContext || window.webkitAudioContext;
    actx = new AC();
    masterGain = actx.createGain();
    masterGain.gain.value = ($('#volume').value / 100);
    masterGain.connect(actx.destination);
  }
  if (actx.state === 'suspended') actx.resume();
  return actx;
}

function currentPos() {
  if (!buffer) return 0;
  if (!isPlaying) return startOffset;
  const rate = S.bypass || !S.slow.on ? 1 : S.slow.speed / 100;
  return clamp(startOffset + (actx.currentTime - startCtxTime) * rate, 0, buffer.duration);
}

function buildLiveGraph() {
  if (graph) {
    try { graph.master.disconnect(); } catch (e) {}
  }
  graph = createGraph(actx, buffer, S, masterGain);
  graph.apply();
}

function startPlayback(offset) {
  ensureCtx();
  if (!buffer) return;
  stopSource();
  if (!graph) buildLiveGraph();

  srcNode = actx.createBufferSource();
  srcNode.buffer = buffer;
  srcNode.playbackRate.value = (S.bypass || !S.slow.on) ? 1 : S.slow.speed / 100;
  srcNode.connect(graph.head);
  srcNode.onended = () => {
    if (isPlaying && currentPos() >= buffer.duration - 0.05) {
      isPlaying = false;
      startOffset = 0;
      updatePlayUI();
      drawWave(0);
      $('#curTime').textContent = fmtTime(0);
    }
  };
  startOffset = clamp(offset, 0, buffer.duration);
  startCtxTime = actx.currentTime;
  srcNode.start(0, startOffset);
  isPlaying = true;
  updatePlayUI();
  tick();
}

function stopSource() {
  if (srcNode) {
    try { srcNode.onended = null; srcNode.stop(); } catch (e) {}
    try { srcNode.disconnect(); } catch (e) {}
    srcNode = null;
  }
}

function pausePlayback() {
  if (!isPlaying) return;
  const pos = currentPos();
  isPlaying = false;
  stopSource();
  startOffset = pos;
  updatePlayUI();
  if (rafId) cancelAnimationFrame(rafId);
}

function togglePlay() {
  if (!buffer) return;
  if (isPlaying) pausePlayback();
  else {
    if (startOffset >= buffer.duration - 0.02) startOffset = 0;
    startPlayback(startOffset);
  }
}

function updatePlayUI() {
  const btn = $('#playBtn');
  btn.classList.toggle('is-playing', isPlaying);
  btn.setAttribute('aria-label', isPlaying ? 'Pause' : 'Play');
}

function tick() {
  if (!isPlaying) return;
  const pos = currentPos();
  const dur = buffer.duration;
  $('#curTime').textContent = fmtTime(pos);
  drawWave(dur ? pos / dur : 0);
  if (pos >= dur - 0.02) {
    isPlaying = false;
    startOffset = 0;
    stopSource();
    updatePlayUI();
    drawWave(0);
    $('#curTime').textContent = fmtTime(0);
    return;
  }
  rafId = requestAnimationFrame(tick);
}

/* ============================================================
   FILE LOADING
   ============================================================ */
const ACCEPTED = ['audio/mpeg', 'audio/mp3', 'audio/wav', 'audio/x-wav', 'audio/wave',
  'audio/ogg', 'audio/mp4', 'audio/x-m4a', 'audio/aac', 'audio/vnd.wave'];
const ACCEPTED_EXT = ['mp3', 'wav', 'ogg', 'm4a', 'aac', 'mp4'];

async function loadFile(file) {
  if (!file) return;
  const ext = (file.name.split('.').pop() || '').toLowerCase();
  const okType = ACCEPTED.includes(file.type) || file.type.startsWith('audio/');
  if (!okType && !ACCEPTED_EXT.includes(ext)) {
    toast('Unsupported file. Please use MP3, WAV, OGG or M4A.', 'err');
    return;
  }
  if (file.size > 120 * 1024 * 1024) {
    toast('That file is over 120 MB — try a smaller one.', 'err');
    return;
  }

  showOverlay('Decoding audio…');
  try {
    ensureCtx();
    const ab = await file.arrayBuffer();
    // decodeAudioData with promise + fallback
    const decoded = await new Promise((res, rej) => {
      const p = actx.decodeAudioData(ab, res, rej);
      if (p && p.then) p.then(res).catch(rej);
    });

    // release previous
    pausePlayback();
    if (graph) { try { graph.master.disconnect(); } catch (e) {} graph = null; }
    stopSource();
    buffer = decoded;
    startOffset = 0;
    isPlaying = false;

    peaks = computePeaks(buffer, 900);
    buildLiveGraph();

    // UI
    $('#fileName').textContent = file.name;
    $('#fileInfo').textContent =
      fmtBytes(file.size) + ' · ' + fmtTime(buffer.duration) + ' · ' +
      buffer.numberOfChannels + 'ch · ' + Math.round(buffer.sampleRate / 1000) + ' kHz';
    $('#trackMeta').textContent = file.name + ' — ' + fmtTime(buffer.duration);
    $('#totTime').textContent = fmtTime(buffer.duration);
    $('#curTime').textContent = fmtTime(0);
    $('#waveEmpty').hidden = true;
    $('#studio').hidden = false;
    $('#downloadBtn').hidden = true;
    $('#exportProgress').hidden = true;

    drawWave(0);
    updatePlayUI();
    updateActiveCount();
    hideOverlay();
    toast('Track loaded — ' + fmtTime(buffer.duration), 'ok');
    $('#studio').scrollIntoView({ behavior: 'smooth', block: 'start' });
  } catch (err) {
    hideOverlay();
    console.error(err);
    toast('Could not decode that file. It may be corrupt or use an unsupported codec.', 'err');
  }
}

/* ============================================================
   UI WIRING
   ============================================================ */
function updateActiveCount() {
  const n = Object.keys(DEFAULTS).filter(k => S[k].on).length;
  const p = S.preset !== 'none' ? 1 : 0;
  $('#activeCount').textContent = (n + p) + ' active';
}

/* ---------------- presets ---------------- */
function setPreset(name) {
  S.preset = name;
  $$('.preset-tab').forEach(t => t.classList.toggle('is-active', t.dataset.preset === name));
  $$('.preset-card').forEach(card => {
    const on = card.dataset.presetCard === name;
    card.classList.toggle('is-on', on);
    card.classList.toggle('is-open', on);
  });
  applyAndRefresh();
  if (name === 'el3') toast('EL3A4RY preset on');
  else if (name === 'echo') toast('PURE ECHO preset on');
  else toast('Preset off');
}

function initPresets() {
  $$('.preset-tab').forEach(tab => {
    tab.addEventListener('click', () => setPreset(tab.dataset.preset));
  });
  $$('[data-reset-preset]').forEach(btn => {
    btn.addEventListener('click', () => {
      const key = btn.dataset.resetPreset;
      S[key] = JSON.parse(JSON.stringify(PRESET_DEFAULTS[key]));
      const card = btn.closest('.preset-card');
      $$('input[data-param]', card).forEach(inp => {
        const [k, prop] = inp.dataset.param.split('.');
        inp.value = S[k][prop];
        syncRangeFill(inp);
        const out = $(`[data-val="${inp.dataset.param}"]`);
        if (out) out.textContent = labelFor(inp.dataset.param, inp.value);
      });
      applyAndRefresh();
      toast('Preset reset');
    });
  });
  // preset cards start closed unless active
  $$('.preset-card').forEach(c => c.classList.remove('is-open'));
}

function syncRangeFill(input) {
  const min = +input.min || 0, max = +input.max || 100;
  const pct = ((+input.value - min) / (max - min)) * 100;
  input.style.setProperty('--fill', pct + '%');
}

function labelFor(param, val) {
  if (param === 'bass.freq') return val + ' Hz';
  if (param === 'slow.speed') return val + '%';
  if (param === 'el3.eq1Freq' || param === 'el3.eq2Freq') return val + ' Hz';
  if (param === 'el3.eq1Gain' || param === 'el3.eq2Gain') return (val > 0 ? '+' : '') + val + ' dB';
  if (param === 'el3.eq1Q' || param === 'el3.eq2Q') return (+val).toFixed(1);
  if (param === 'el3.compGain' || param === 'el3.amp') return (val > 0 ? '+' : '') + val + ' dB';
  if (param === 'el3.limit') return '-' + Math.round(val * 0.04 * 100) / 100 + ' dB';
  if (param === 'echo.delay') return val + ' ms';
  return val + '%';
}

function applyAndRefresh() {
  if (graph) graph.apply();
  updateActiveCount();
}

function initControls() {
  // effect switches
  $$('.switch input[data-on]').forEach(inp => {
    const key = inp.dataset.on;
    inp.checked = S[key].on;
    inp.addEventListener('change', () => {
      S[key].on = inp.checked;
      const card = inp.closest('.fx-card');
      card.classList.toggle('is-on', inp.checked);
      if (inp.checked) card.classList.add('is-open');
      applyAndRefresh();
      if (inp.checked) toast(card.querySelector('.fx-name').firstChild.textContent.trim() + ' on');
    });
  });

  // sliders
  $$('input[data-param]').forEach(inp => {
    const path = inp.dataset.param;
    const [key, prop] = path.split('.');
    if (inp.type === 'checkbox') {
      inp.checked = !!S[key][prop];
    } else {
      inp.value = S[key][prop];
      syncRangeFill(inp);
    }
    const out = $(`[data-val="${path}"]`);
    if (out) out.textContent = labelFor(path, inp.value);

    inp.addEventListener('input', () => {
      if (inp.type === 'checkbox') {
        S[key][prop] = inp.checked;
      } else {
        S[key][prop] = +inp.value;
        syncRangeFill(inp);
        if (out) out.textContent = labelFor(path, inp.value);
      }
      applyAndRefresh();
      // slow speed change while playing → restart at position
      if (path === 'slow.speed' && isPlaying) {
        const pos = currentPos();
        startPlayback(pos);
      }
    });
  });

  // reset per effect
  $$('.fx-reset').forEach(btn => {
    btn.addEventListener('click', () => {
      const key = btn.dataset.reset;
      S[key] = JSON.parse(JSON.stringify(DEFAULTS[key]));
      const card = btn.closest('.fx-card');
      const sw = card.querySelector('input[data-on]');
      sw.checked = S[key].on;
      card.classList.toggle('is-on', S[key].on);
      $$('input[data-param]', card).forEach(inp => {
        const [k, prop] = inp.dataset.param.split('.');
        if (inp.type === 'checkbox') inp.checked = !!S[k][prop];
        else { inp.value = S[k][prop]; syncRangeFill(inp); }
        const out = $(`[data-val="${inp.dataset.param}"]`);
        if (out) out.textContent = labelFor(inp.dataset.param, inp.value);
      });
      applyAndRefresh();
      toast('Reset ' + card.querySelector('.fx-name').firstChild.textContent.trim());
    });
  });

  // open/close card on header click
  $$('.fx-card').forEach(card => {
    card.querySelector('.fx-top').addEventListener('click', (e) => {
      if (e.target.closest('.switch')) return;
      card.classList.toggle('is-open');
    });
  });

  // volume
  const vol = $('#volume');
  syncRangeFill(vol);
  vol.addEventListener('input', () => {
    syncRangeFill(vol);
    if (masterGain) masterGain.gain.value = vol.value / 100;
  });

  // play
  $('#playBtn').addEventListener('click', togglePlay);

  // seek
  $('#waveform').addEventListener('click', (e) => {
    if (!buffer) return;
    const rect = e.currentTarget.getBoundingClientRect();
    const p = clamp((e.clientX - rect.left) / rect.width, 0, 1);
    const pos = p * buffer.duration;
    if (isPlaying) startPlayback(pos);
    else { startOffset = pos; $('#curTime').textContent = fmtTime(pos); drawWave(p); }
  });

  // A/B
  $$('.ab-btn').forEach(btn => {
    btn.addEventListener('click', () => {
      const mode = btn.dataset.ab;
      $$('.ab-btn').forEach(b => b.classList.toggle('is-active', b === btn));
      S.bypass = mode === 'original';
      $('#bypassBtn').setAttribute('aria-pressed', String(S.bypass));
      if (isPlaying) { const pos = currentPos(); startPlayback(pos); }
      else applyAndRefresh();
      applyAndRefresh();
    });
  });

  // bypass
  $('#bypassBtn').addEventListener('click', () => {
    S.bypass = !S.bypass;
    $('#bypassBtn').setAttribute('aria-pressed', String(S.bypass));
    $$('.ab-btn').forEach(b => b.classList.toggle('is-active', b.dataset.ab === (S.bypass ? 'original' : 'processed')));
    if (isPlaying) { const pos = currentPos(); startPlayback(pos); }
    applyAndRefresh();
    toast(S.bypass ? 'Effects bypassed — hearing original' : 'Effects active');
  });

  // reset all
  $('#resetAll').addEventListener('click', () => {
    Object.keys(DEFAULTS).forEach(k => { S[k] = JSON.parse(JSON.stringify(DEFAULTS[k])); });
    Object.keys(PRESET_DEFAULTS).forEach(k => { S[k] = JSON.parse(JSON.stringify(PRESET_DEFAULTS[k])); });
    S.preset = 'none';
    $$('.preset-tab').forEach(t => t.classList.toggle('is-active', t.dataset.preset === 'none'));
    $$('.preset-card').forEach(c => c.classList.remove('is-on', 'is-open'));
    S.bypass = false;
    $('#bypassBtn').setAttribute('aria-pressed', 'false');
    $$('.ab-btn').forEach(b => b.classList.toggle('is-active', b.dataset.ab === 'processed'));
    $$('.fx-card').forEach(card => {
      const key = card.dataset.fx;
      card.classList.remove('is-on', 'is-open');
      const sw = card.querySelector('input[data-on]');
      if (sw) sw.checked = false;
      $$('input[data-param]', card).forEach(inp => {
        const [k, prop] = inp.dataset.param.split('.');
        if (inp.type === 'checkbox') inp.checked = !!S[k][prop];
        else { inp.value = S[k][prop]; syncRangeFill(inp); }
        const out = $(`[data-val="${inp.dataset.param}"]`);
        if (out) out.textContent = labelFor(inp.dataset.param, inp.value);
      });
    });
    if (isPlaying) { const pos = currentPos(); startPlayback(pos); }
    applyAndRefresh();
    toast('All effects reset');
  });

  // upload triggers
  const openPicker = () => $('#fileInput').click();
  $('#uploadBtn').addEventListener('click', (e) => { e.stopPropagation(); openPicker(); });
  $('#headerUpload').addEventListener('click', openPicker);
  $('#changeTrack').addEventListener('click', openPicker);
  $('#dropZone').addEventListener('click', openPicker);
  $('#dropZone').addEventListener('keydown', (e) => {
    if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); openPicker(); }
  });
  $('#fileInput').addEventListener('change', (e) => {
    const f = e.target.files && e.target.files[0];
    if (f) loadFile(f);
    e.target.value = '';
  });

  // drag & drop
  const dz = $('#dropZone');
  ['dragenter', 'dragover'].forEach(ev => dz.addEventListener(ev, (e) => {
    e.preventDefault(); dz.classList.add('dragover');
  }));
  ['dragleave', 'drop'].forEach(ev => dz.addEventListener(ev, (e) => {
    e.preventDefault(); dz.classList.remove('dragover');
  }));
  dz.addEventListener('drop', (e) => {
    const f = e.dataTransfer.files && e.dataTransfer.files[0];
    if (f) loadFile(f);
  });
  // allow drop anywhere on studio
  window.addEventListener('dragover', (e) => e.preventDefault());
  window.addEventListener('drop', (e) => {
    e.preventDefault();
    if (e.target.closest('#dropZone')) return;
    const f = e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0];
    if (f) loadFile(f);
  });

  // export
  $('#exportWav').addEventListener('click', () => doExport('wav'));
  $('#exportMp3').addEventListener('click', () => doExport('mp3'));

  // resize redraw
  let rz;
  window.addEventListener('resize', () => {
    clearTimeout(rz);
    rz = setTimeout(() => drawWave(buffer ? currentPos() / buffer.duration : 0), 120);
  });
}

/* ============================================================
   EXPORT — offline render of the FULL track
   ============================================================ */
function setProgress(pct, text) {
  $('#exportProgress').hidden = false;
  $('#exportBar').style.width = clamp(pct, 0, 100) + '%';
  if (text) $('#exportStatus').textContent = text;
}

async function renderOffline() {
  const rate = (S.bypass || !S.slow.on) ? 1 : S.slow.speed / 100;
  const outDur = buffer.duration / rate;
  const sampleRate = 44100;
  const frames = Math.ceil(outDur * sampleRate);
  const OAC = window.OfflineAudioContext || window.webkitOfflineAudioContext;
  const octx = new OAC(2, frames, sampleRate);

  const og = createGraph(octx, buffer, S, octx.destination);
  og.apply();

  const osrc = octx.createBufferSource();
  osrc.buffer = buffer;
  osrc.playbackRate.value = rate;
  osrc.connect(og.head);
  osrc.start(0);

  const rendered = await octx.startRendering();
  return rendered;
}

function audioBufferToWav(buf) {
  const numCh = buf.numberOfChannels;
  const len = buf.length;
  const sampleRate = buf.sampleRate;
  const bytesPerSample = 2;
  const blockAlign = numCh * bytesPerSample;
  const dataSize = len * blockAlign;
  const ab = new ArrayBuffer(44 + dataSize);
  const view = new DataView(ab);

  const writeStr = (off, s) => { for (let i = 0; i < s.length; i++) view.setUint8(off + i, s.charCodeAt(i)); };
  writeStr(0, 'RIFF');
  view.setUint32(4, 36 + dataSize, true);
  writeStr(8, 'WAVE');
  writeStr(12, 'fmt ');
  view.setUint32(16, 16, true);
  view.setUint16(20, 1, true);
  view.setUint16(22, numCh, true);
  view.setUint32(24, sampleRate, true);
  view.setUint32(28, sampleRate * blockAlign, true);
  view.setUint16(32, blockAlign, true);
  view.setUint16(34, 16, true);
  writeStr(36, 'data');
  view.setUint32(40, dataSize, true);

  const chans = [];
  for (let c = 0; c < numCh; c++) chans.push(buf.getChannelData(c));
  let off = 44;
  for (let i = 0; i < len; i++) {
    for (let c = 0; c < numCh; c++) {
      let s = clamp(chans[c][i], -1, 1);
      view.setInt16(off, s < 0 ? s * 0x8000 : s * 0x7FFF, true);
      off += 2;
    }
  }
  return new Blob([ab], { type: 'audio/wav' });
}

function floatTo16(input) {
  const out = new Int16Array(input.length);
  for (let i = 0; i < input.length; i++) {
    const s = clamp(input[i], -1, 1);
    out[i] = s < 0 ? s * 0x8000 : s * 0x7FFF;
  }
  return out;
}

async function encodeMp3(buf, onProgress) {
  if (typeof lamejs === 'undefined') throw new Error('MP3 encoder not available');
  const numCh = Math.min(2, buf.numberOfChannels);
  const sampleRate = buf.sampleRate;
  const kbps = 192;
  const enc = new lamejs.Mp3Encoder(numCh, sampleRate, kbps);

  const left = buf.getChannelData(0);
  const right = numCh > 1 ? buf.getChannelData(1) : null;
  const blockSize = 1152;
  const total = left.length;
  const chunks = [];

  for (let i = 0; i < total; i += blockSize) {
    const l = floatTo16(left.subarray(i, Math.min(total, i + blockSize)));
    let out;
    if (numCh > 1) {
      const r = floatTo16(right.subarray(i, Math.min(total, i + blockSize)));
      out = enc.encodeBuffer(l, r);
    } else {
      out = enc.encodeBuffer(l);
    }
    if (out.length > 0) chunks.push(new Int8Array(out));
    if (i % (blockSize * 200) === 0) {
      onProgress(i / total);
      await new Promise(r => setTimeout(r, 0));
    }
  }
  const end = enc.flush();
  if (end.length > 0) chunks.push(new Int8Array(end));
  onProgress(1);
  return new Blob(chunks, { type: 'audio/mpeg' });
}

async function doExport(format) {
  if (!buffer) { toast('Load a track first.', 'err'); return; }
  const wavBtn = $('#exportWav'), mp3Btn = $('#exportMp3');
  wavBtn.disabled = mp3Btn.disabled = true;
  $('#downloadBtn').hidden = true;
  setProgress(2, 'Rendering full track…');

  try {
    // let the UI paint
    await new Promise(r => setTimeout(r, 60));
    const rendered = await renderOffline();
    setProgress(45, 'Encoding ' + format.toUpperCase() + '…');
    await new Promise(r => setTimeout(r, 30));

    let blob, ext;
    if (format === 'wav') {
      blob = audioBufferToWav(rendered);
      ext = 'wav';
      setProgress(90, 'Writing WAV…');
    } else {
      blob = await encodeMp3(rendered, (p) => setProgress(45 + p * 50, 'Encoding MP3… ' + Math.round(p * 100) + '%'));
      ext = 'mp3';
    }

    if (lastExportUrl) URL.revokeObjectURL(lastExportUrl);
    lastExportUrl = URL.createObjectURL(blob);
    const base = ($('#fileName').textContent || 'track').replace(/\.[^.]+$/, '');
    lastExportName = base + '-echo-studio.' + ext;

    const dl = $('#downloadBtn');
    dl.href = lastExportUrl;
    dl.download = lastExportName;
    dl.hidden = false;

    setProgress(100, 'Done — ' + fmtBytes(blob.size));
    toast('Export ready — ' + fmtBytes(blob.size), 'ok');
    setTimeout(() => { $('#exportProgress').hidden = true; }, 2500);
  } catch (err) {
    console.error(err);
    $('#exportProgress').hidden = true;
    toast('Export failed: ' + (err && err.message ? err.message : 'unknown error'), 'err');
  } finally {
    wavBtn.disabled = mp3Btn.disabled = false;
  }
}

/* ============================================================
   BOOT
   ============================================================ */
document.addEventListener('DOMContentLoaded', () => {
  initControls();
  initPresets();
  // initial fill for all ranges
  $$('input[type=range]').forEach(syncRangeFill);
  // pre-warm nothing; AudioContext is created on first gesture
  window.addEventListener('beforeunload', () => {
    if (lastExportUrl) URL.revokeObjectURL(lastExportUrl);
  });
});
