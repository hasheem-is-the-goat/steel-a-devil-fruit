// ═══════════════════════════════════════════════
//  FLIPTRIS — Full Game Engine
//  Features: Tetris gameplay + block flipping,
//  ghost piece, hold, next preview, combos,
//  line-clear animations, mobile controls
// ═══════════════════════════════════════════════

'use strict';

/* ─── Constants ─── */
const COLS        = 10;
const ROWS        = 20;
let   CELL        = 30;          // canvas cell size — set dynamically
const HIDDEN_ROWS = 2;           // rows above visible area
const LOCK_DELAY  = 500;         // ms before piece locks
const MAX_FLIPS   = 3;           // flips allowed per piece
const COLORS = {
  I: '#00f0f0',
  O: '#f0f000',
  T: '#a000f0',
  S: '#00f000',
  Z: '#f00000',
  J: '#0000f0',
  L: '#f0a000',
  G: '#1a3a5c',   // ghost
};
const PIECES = {
  I: { shape: [[0,0,0,0],[1,1,1,1],[0,0,0,0],[0,0,0,0]], color:'I' },
  O: { shape: [[1,1],[1,1]], color:'O' },
  T: { shape: [[0,1,0],[1,1,1],[0,0,0]], color:'T' },
  S: { shape: [[0,1,1],[1,1,0],[0,0,0]], color:'S' },
  Z: { shape: [[1,1,0],[0,1,1],[0,0,0]], color:'Z' },
  J: { shape: [[1,0,0],[1,1,1],[0,0,0]], color:'J' },
  L: { shape: [[0,0,1],[1,1,1],[0,0,0]], color:'L' },
};
const PIECE_KEYS = Object.keys(PIECES);
const SCORE_TABLE = [0, 100, 300, 500, 800];   // 0-4 lines
const LEVEL_SPEEDS = [800,700,600,500,400,300,250,200,150,100,80];

/* ─── DOM refs ─── */
const canvas      = document.getElementById('game-canvas');
const ctx         = canvas.getContext('2d');
const nextCanvas  = document.getElementById('next-canvas');
const nextCtx     = nextCanvas.getContext('2d');
const heldCanvas  = document.getElementById('held-canvas');
const heldCtx     = heldCanvas.getContext('2d');

const elScore    = document.getElementById('score');
const elLevel    = document.getElementById('level');
const elLines    = document.getElementById('lines');
const elFlips    = document.getElementById('flips');
const elCombo    = document.getElementById('combo');
const elHiScore  = document.getElementById('hi-score');

const overlay        = document.getElementById('overlay');
const pauseOverlay   = document.getElementById('pause-overlay');
const startBtn       = document.getElementById('start-btn');
const resumeBtn      = document.getElementById('resume-btn');
const overlaySub     = document.getElementById('overlay-sub');
const overlayTitle   = document.getElementById('overlay-title');

/* ─── State ─── */
let board, current, next, held;
let score, level, lines, combo, flipsLeft;
let hiScore = +localStorage.getItem('fliptris_hi') || 0;
let gameRunning, paused, gameOver;
let lockTimer, dropInterval, animFrame;
let lastTime = 0, dropCounter = 0;
let flashRows = [];    // rows currently flashing
let heldUsed = false;  // can't hold twice in a row

/* ─── Bag randomizer ─── */
let bag = [];
function nextBag() {
  if (bag.length === 0) bag = shuffle([...PIECE_KEYS]);
  return bag.pop();
}
function shuffle(arr) {
  for (let i = arr.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [arr[i], arr[j]] = [arr[j], arr[i]];
  }
  return arr;
}

/* ─── Board ─── */
function createBoard() {
  return Array.from({ length: ROWS + HIDDEN_ROWS }, () => Array(COLS).fill(0));
}

/* ─── Piece factory ─── */
function makePiece(key) {
  const def = PIECES[key];
  return {
    key,
    color: def.color,
    shape: def.shape.map(r => [...r]),
    x: Math.floor((COLS - def.shape[0].length) / 2),
    y: 0,
    rotState: 0,
  };
}

/* ─── Collision ─── */
function collides(piece, dx=0, dy=0, shape=null) {
  const s = shape || piece.shape;
  for (let r = 0; r < s.length; r++) {
    for (let c = 0; c < s[r].length; c++) {
      if (!s[r][c]) continue;
      const nx = piece.x + c + dx;
      const ny = piece.y + r + dy;
      if (nx < 0 || nx >= COLS || ny >= ROWS + HIDDEN_ROWS) return true;
      if (ny >= 0 && board[ny][nx]) return true;
    }
  }
  return false;
}

/* ─── Rotation (Full SRS — all 4 states, CW + CCW) ─── */

// Rotate shape clockwise
function rotateCW(shape) {
  const N = shape.length;
  return shape[0].map((_, c) => shape.map((_, r) => shape[N - 1 - r][c]));
}
// Rotate shape counter-clockwise
function rotateCCW(shape) {
  const rows = shape.length, cols = shape[0].length;
  return Array.from({ length: cols }, (_, c) =>
    Array.from({ length: rows }, (_, r) => shape[r][cols - 1 - c])
  );
}

// Full SRS wall-kick data (state transitions 0→1, 1→2, 2→3, 3→0 for CW)
// Each entry: [dx, dy] offsets to try
const SRS_KICKS_CW = {
  default: [
    [[0,0],[-1,0],[-1,1],[0,-2],[-1,-2]],  // 0→1
    [[0,0],[1,0],[1,-1],[0,2],[1,2]],        // 1→2
    [[0,0],[1,0],[1,1],[0,-2],[1,-2]],       // 2→3
    [[0,0],[-1,0],[-1,-1],[0,2],[-1,2]],    // 3→0
  ],
  I: [
    [[0,0],[-2,0],[1,0],[-2,-1],[1,2]],     // 0→1
    [[0,0],[-1,0],[2,0],[-1,2],[2,-1]],     // 1→2
    [[0,0],[2,0],[-1,0],[2,1],[-1,-2]],     // 2→3
    [[0,0],[1,0],[-2,0],[1,-2],[-2,1]],     // 3→0
  ],
};
const SRS_KICKS_CCW = {
  default: [
    [[0,0],[1,0],[1,1],[0,-2],[1,-2]],       // 0→3
    [[0,0],[1,0],[1,-1],[0,2],[1,2]],        // 1→0
    [[0,0],[-1,0],[-1,1],[0,-2],[-1,-2]],   // 2→1
    [[0,0],[-1,0],[-1,-1],[0,2],[-1,2]],    // 3→2
  ],
  I: [
    [[0,0],[-1,0],[2,0],[-1,2],[2,-1]],     // 0→3
    [[0,0],[2,0],[-1,0],[2,1],[-1,-2]],     // 1→0
    [[0,0],[1,0],[-2,0],[1,-2],[-2,1]],     // 2→1
    [[0,0],[-2,0],[1,0],[-2,-1],[1,2]],     // 3→2
  ],
};

function tryRotateCW(piece) {
  if (!gameRunning || paused || gameOver) return false;
  const newShape = rotateCW(piece.shape);
  const state = piece.rotState || 0;
  const kickTable = piece.key === 'I' ? SRS_KICKS_CW.I : SRS_KICKS_CW.default;
  const kicks = kickTable[state % 4];
  for (const [dx, dy] of kicks) {
    if (!collides(piece, dx, dy, newShape)) {
      piece.shape = newShape;
      piece.x += dx;
      piece.y += dy;
      piece.rotState = (state + 1) % 4;
      resetLockTimer();
      return true;
    }
  }
  return false;
}

function tryRotateCCW(piece) {
  if (!gameRunning || paused || gameOver) return false;
  const newShape = rotateCCW(piece.shape);
  const state = piece.rotState || 0;
  const kickTable = piece.key === 'I' ? SRS_KICKS_CCW.I : SRS_KICKS_CCW.default;
  const kicks = kickTable[state % 4];
  for (const [dx, dy] of kicks) {
    if (!collides(piece, dx, dy, newShape)) {
      piece.shape = newShape;
      piece.x += dx;
      piece.y += dy;
      piece.rotState = (state + 3) % 4;  // -1 mod 4
      resetLockTimer();
      return true;
    }
  }
  return false;
}

// 180° rotation (two CW rotations)
function tryRotate180(piece) {
  if (!gameRunning || paused || gameOver) return false;
  const clone = { ...piece, shape: piece.shape.map(r => [...r]), rotState: piece.rotState || 0 };
  if (tryRotateCW(clone) && tryRotateCW(clone)) {
    piece.shape = clone.shape;
    piece.x = clone.x;
    piece.y = clone.y;
    piece.rotState = clone.rotState;
    resetLockTimer();
    return true;
  }
  return false;
}

/* ─── Flip (mirror horizontally then vertical) ─── */
function flipPiece() {
  if (!gameRunning || paused || gameOver || flipsLeft <= 0) return;

  // alternate between horizontal and vertical flip
  const flipH = (s) => s.map(r => [...r].reverse());
  const flipV = (s) => [...s].reverse().map(r => [...r]);

  // try H flip first, then V, then combined
  const attempts = [
    flipH(current.shape),
    flipV(current.shape),
    flipV(flipH(current.shape)),
  ];

  for (const newShape of attempts) {
    if (!collides(current, 0, 0, newShape)) {
      // animate flip
      triggerFlipAnimation();
      current.shape = newShape;
      flipsLeft--;
      elFlips.textContent = flipsLeft;
      styleFlipCounter();
      resetLockTimer();
      return;
    }
    // try with kicks
    for (const [dx, dy] of [[-1,0],[1,0],[0,-1]]) {
      if (!collides(current, dx, dy, newShape)) {
        triggerFlipAnimation();
        current.shape = newShape;
        current.x += dx;
        current.y += dy;
        flipsLeft--;
        elFlips.textContent = flipsLeft;
        styleFlipCounter();
        resetLockTimer();
        return;
      }
    }
  }
}

function styleFlipCounter() {
  elFlips.style.color = flipsLeft > 1 ? 'var(--accent3)' : flipsLeft === 1 ? 'var(--accent2)' : 'var(--text-dim)';
  elFlips.style.textShadow = flipsLeft > 0 ? 'var(--glow-y)' : 'none';
}

/* ─── Flip animation overlay ─── */
let flipAnim = 0;
function triggerFlipAnimation() {
  flipAnim = 12;  // frames
}

/* ─── Ghost piece ─── */
function getGhostY() {
  let dy = 0;
  while (!collides(current, 0, dy + 1)) dy++;
  return current.y + dy;
}

/* ─── Lock piece ─── */
function lockPiece() {
  clearTimeout(lockTimer);
  lockTimer = null;

  for (let r = 0; r < current.shape.length; r++) {
    for (let c = 0; c < current.shape[r].length; c++) {
      if (!current.shape[r][c]) continue;
      const ny = current.y + r;
      const nx = current.x + c;
      if (ny < 0) { triggerGameOver(); return; }
      board[ny][nx] = current.color;
    }
  }

  // Check game over (piece locked in hidden rows)
  if (current.y <= 0) { triggerGameOver(); return; }

  clearLines();
  spawnNext();
}

/* ─── Clear lines ─── */
function clearLines() {
  const full = [];
  for (let r = board.length - 1; r >= 0; r--) {
    if (board[r].every(c => c)) full.push(r);
  }
  if (full.length === 0) {
    combo = 0;
    elCombo.textContent = 0;
    return;
  }

  // Flash effect
  flashRows = full;
  setTimeout(() => {
    flashRows = [];
    // Remove lines
    for (const r of full) board.splice(r, 1);
    // Add blank rows at top
    while (board.length < ROWS + HIDDEN_ROWS)
      board.unshift(Array(COLS).fill(0));

    // Score
    combo++;
    const earned = SCORE_TABLE[Math.min(full.length, 4)] * level + (combo > 1 ? 50 * combo * level : 0);
    score += earned;
    lines += full.length;
    level = Math.floor(lines / 10) + 1;

    elScore.textContent = score;
    elLevel.textContent = level;
    elLines.textContent = lines;
    elCombo.textContent = combo > 1 ? combo : 0;

    popAnimation(elScore);
    if (combo > 1) popAnimation(elCombo);

    if (score > hiScore) {
      hiScore = score;
      localStorage.setItem('fliptris_hi', hiScore);
      elHiScore.textContent = hiScore;
    }
  }, 180);
}

function popAnimation(el) {
  el.classList.remove('score-pop');
  void el.offsetWidth;
  el.classList.add('score-pop');
}

/* ─── Spawn ─── */
function spawnNext() {
  heldUsed = false;
  current = next;
  current.x = Math.floor((COLS - current.shape[0].length) / 2);
  current.y = 0;
  flipsLeft = MAX_FLIPS;
  elFlips.textContent = flipsLeft;
  styleFlipCounter();
  next = makePiece(nextBag());
  drawPreview(nextCtx, next, nextCanvas.width, nextCanvas.height);

  if (collides(current)) {
    triggerGameOver();
  }
}

/* ─── Hold ─── */
function holdPiece() {
  if (!gameRunning || paused || gameOver || heldUsed) return;
  heldUsed = true;

  if (!held) {
    held = makePiece(current.key);
    spawnNext();
  } else {
    const tmp = makePiece(current.key);
    current = makePiece(held.key);
    current.x = Math.floor((COLS - current.shape[0].length) / 2);
    current.y = 0;
    held = tmp;
    flipsLeft = MAX_FLIPS;
    elFlips.textContent = flipsLeft;
    styleFlipCounter();
  }
  drawPreview(heldCtx, held, heldCanvas.width, heldCanvas.height);
}

/* ─── Drop ─── */
function softDrop() {
  if (!gameRunning || paused || gameOver) return;
  if (!collides(current, 0, 1)) {
    current.y++;
    score++;
    elScore.textContent = score;
    dropCounter = 0;
    resetLockTimer();
  } else {
    startLockTimer();
  }
}

function hardDrop() {
  if (!gameRunning || paused || gameOver) return;
  const dy = getGhostY() - current.y;
  current.y = getGhostY();
  score += dy * 2;
  elScore.textContent = score;
  dropCounter = 0;
  lockPiece();
}

/* ─── Lock timer ─── */
function startLockTimer() {
  if (lockTimer) return;
  lockTimer = setTimeout(lockPiece, LOCK_DELAY);
}
function resetLockTimer() {
  clearTimeout(lockTimer);
  lockTimer = null;
}

/* ─── Game loop ─── */
function gameLoop(ts) {
  if (!gameRunning || paused || gameOver) return;
  const delta = ts - lastTime;
  lastTime = ts;

  dropCounter += delta;
  const speed = LEVEL_SPEEDS[Math.min(level - 1, LEVEL_SPEEDS.length - 1)];
  if (dropCounter >= speed) {
    dropCounter = 0;
    if (!collides(current, 0, 1)) {
      current.y++;
      resetLockTimer();
    } else {
      startLockTimer();
    }
  }

  draw();
  animFrame = requestAnimationFrame(gameLoop);
}

/* ─── Drawing ─── */
function draw() {
  // Clear
  ctx.fillStyle = '#000';
  ctx.fillRect(0, 0, canvas.width, canvas.height);

  // Grid lines
  ctx.strokeStyle = 'rgba(0,255,255,.05)';
  ctx.lineWidth = .5;
  for (let c = 1; c < COLS; c++) {
    ctx.beginPath();
    ctx.moveTo(c * CELL, 0);
    ctx.lineTo(c * CELL, canvas.height);
    ctx.stroke();
  }
  for (let r = 1; r < ROWS; r++) {
    ctx.beginPath();
    ctx.moveTo(0, r * CELL);
    ctx.lineTo(canvas.width, r * CELL);
    ctx.stroke();
  }

  // Board cells
  for (let r = HIDDEN_ROWS; r < ROWS + HIDDEN_ROWS; r++) {
    const drawR = r - HIDDEN_ROWS;
    const isFlash = flashRows.includes(r);
    for (let c = 0; c < COLS; c++) {
      if (board[r][c]) {
        if (isFlash) {
          const t = Date.now() / 80;
          const bright = Math.sin(t) > 0 ? '#fff' : COLORS[board[r][c]];
          drawCell(ctx, c, drawR, bright, true);
        } else {
          drawCell(ctx, c, drawR, COLORS[board[r][c]]);
        }
      }
    }
  }

  if (!current) return;

  // Update rotation state HUD
  const rotSymbols = ['↑', '→', '↓', '←'];
  const elRot = document.getElementById('rot-state');
  if (elRot) elRot.textContent = rotSymbols[current.rotState || 0];

  // Ghost piece
  const ghostY = getGhostY();
  for (let r = 0; r < current.shape.length; r++) {
    for (let c = 0; c < current.shape[r].length; c++) {
      if (!current.shape[r][c]) continue;
      const gx = current.x + c;
      const gy = ghostY + r - HIDDEN_ROWS;
      if (gy < 0) continue;
      drawGhostCell(ctx, gx, gy, COLORS[current.color]);
    }
  }

  // Current piece
  for (let r = 0; r < current.shape.length; r++) {
    for (let c = 0; c < current.shape[r].length; c++) {
      if (!current.shape[r][c]) continue;
      const px = current.x + c;
      const py = current.y + r - HIDDEN_ROWS;
      if (py < 0) continue;
      drawCell(ctx, px, py, COLORS[current.color]);
    }
  }

  // Flip animation
  if (flipAnim > 0) {
    const alpha = flipAnim / 12;
    ctx.save();
    ctx.globalAlpha = alpha * 0.5;
    ctx.fillStyle = '#00ffff';
    ctx.fillRect(0, 0, canvas.width, canvas.height);
    ctx.restore();
    flipAnim--;
  }
}

function drawCell(ctx, x, y, color, bright=false) {
  const px = x * CELL, py = y * CELL;
  const pad = 1;

  // Fill
  ctx.fillStyle = color;
  ctx.fillRect(px + pad, py + pad, CELL - pad*2, CELL - pad*2);

  // Glow
  ctx.shadowColor = color;
  ctx.shadowBlur = bright ? 20 : 8;
  ctx.fillRect(px + pad, py + pad, CELL - pad*2, CELL - pad*2);
  ctx.shadowBlur = 0;

  // Highlight top-left
  ctx.fillStyle = 'rgba(255,255,255,.25)';
  ctx.fillRect(px + pad, py + pad, CELL - pad*2, 3);
  ctx.fillRect(px + pad, py + pad, 3, CELL - pad*2);

  // Darken bottom-right
  ctx.fillStyle = 'rgba(0,0,0,.35)';
  ctx.fillRect(px + pad, py + CELL - pad - 3, CELL - pad*2, 3);
  ctx.fillRect(px + CELL - pad - 3, py + pad, 3, CELL - pad*2);
}

function drawGhostCell(ctx, x, y, color) {
  const px = x * CELL, py = y * CELL;
  ctx.strokeStyle = color;
  ctx.globalAlpha = .25;
  ctx.lineWidth = 1.5;
  ctx.strokeRect(px + 2, py + 2, CELL - 4, CELL - 4);
  ctx.globalAlpha = 1;
}

function drawPreview(pCtx, piece, w, h) {
  pCtx.clearRect(0, 0, w, h);
  pCtx.fillStyle = '#000';
  pCtx.fillRect(0, 0, w, h);

  if (!piece) return;
  const s = piece.shape;
  const rows = s.length, cols = s[0].length;
  const cs = Math.min(Math.floor(w / (cols + 1)), Math.floor(h / (rows + 1)));
  const ox = Math.floor((w - cols * cs) / 2);
  const oy = Math.floor((h - rows * cs) / 2);

  for (let r = 0; r < rows; r++) {
    for (let c = 0; c < cols; c++) {
      if (!s[r][c]) continue;
      const px = ox + c * cs, py = oy + r * cs;
      const color = COLORS[piece.color];
      pCtx.fillStyle = color;
      pCtx.shadowColor = color;
      pCtx.shadowBlur = 6;
      pCtx.fillRect(px + 1, py + 1, cs - 2, cs - 2);
      pCtx.shadowBlur = 0;
      pCtx.fillStyle = 'rgba(255,255,255,.2)';
      pCtx.fillRect(px + 1, py + 1, cs - 2, 2);
    }
  }
}

/* ─── Game over ─── */
function triggerGameOver() {
  gameOver = true;
  gameRunning = false;
  cancelAnimationFrame(animFrame);
  clearTimeout(lockTimer);

  // Animate board fill
  let row = ROWS - 1;
  const fillInterval = setInterval(() => {
    if (row < 0) {
      clearInterval(fillInterval);
      overlayTitle.textContent = 'GAME OVER';
      overlaySub.textContent = `Score: ${score}  |  Press ENTER or tap START`;
      startBtn.textContent = 'PLAY AGAIN';
      overlay.classList.remove('hidden');
      return;
    }
    for (let c = 0; c < COLS; c++) board[row + HIDDEN_ROWS][c] = 'I';
    draw();
    row--;
  }, 40);
}

/* ─── Init / Start ─── */
function initGame() {
  board     = createBoard();
  bag       = [];
  held      = null;
  heldUsed  = false;
  score     = 0;
  level     = 1;
  lines     = 0;
  combo     = 0;
  flipsLeft = MAX_FLIPS;
  gameOver  = false;
  paused    = false;
  dropCounter = 0;
  flashRows = [];
  flipAnim  = 0;

  clearTimeout(lockTimer);
  lockTimer = null;

  elScore.textContent = 0;
  elLevel.textContent = 1;
  elLines.textContent = 0;
  elFlips.textContent = MAX_FLIPS;
  elCombo.textContent = 0;
  elHiScore.textContent = hiScore;
  styleFlipCounter();

  // Clear previews
  nextCtx.clearRect(0, 0, nextCanvas.width, nextCanvas.height);
  heldCtx.clearRect(0, 0, heldCanvas.width, heldCanvas.height);

  next = makePiece(nextBag());
  spawnNext();
}

function startGame() {
  overlay.classList.add('hidden');
  pauseOverlay.classList.add('hidden');
  initGame();
  gameRunning = true;
  lastTime = performance.now();
  cancelAnimationFrame(animFrame);
  animFrame = requestAnimationFrame(gameLoop);
}

function togglePause() {
  if (!gameRunning || gameOver) return;
  paused = !paused;
  if (paused) {
    pauseOverlay.classList.remove('hidden');
    cancelAnimationFrame(animFrame);
  } else {
    pauseOverlay.classList.add('hidden');
    lastTime = performance.now();
    animFrame = requestAnimationFrame(gameLoop);
  }
}

/* ─── Input ─── */
const keys = {};
document.addEventListener('keydown', e => {
  if (keys[e.code]) return;  // prevent repeat for these
  keys[e.code] = true;

  if (!gameRunning && !gameOver && e.code === 'Enter') { startGame(); return; }
  if (gameOver && e.code === 'Enter') { startGame(); return; }

  switch (e.code) {
    case 'ArrowLeft':  move(-1); break;
    case 'ArrowRight': move(1);  break;
    case 'ArrowUp':
    case 'KeyX':       tryRotateCW(current); break;          // CW
    case 'KeyZ':       tryRotateCCW(current); break;         // CCW
    case 'KeyA':       tryRotate180(current); break;         // 180°
    case 'ArrowDown':  softDrop(); break;
    case 'Space':      e.preventDefault(); hardDrop(); break;
    case 'KeyF':       flipPiece(); break;
    case 'KeyC':
    case 'ShiftLeft':
    case 'ShiftRight': holdPiece(); break;
    case 'KeyP':       togglePause(); break;
  }
});
document.addEventListener('keyup', e => { keys[e.code] = false; });

// DAS (Delayed Auto Shift)
let dasTimer = null, arrTimer = null;
document.addEventListener('keydown', e => {
  if (e.code === 'ArrowLeft' || e.code === 'ArrowRight') {
    const dir = e.code === 'ArrowLeft' ? -1 : 1;
    clearTimeout(dasTimer); clearInterval(arrTimer);
    dasTimer = setTimeout(() => {
      arrTimer = setInterval(() => move(dir), 50);
    }, 170);
  }
});
document.addEventListener('keyup', e => {
  if (e.code === 'ArrowLeft' || e.code === 'ArrowRight') {
    clearTimeout(dasTimer); clearInterval(arrTimer);
  }
});

function move(dx) {
  if (!gameRunning || paused || gameOver) return;
  if (!collides(current, dx, 0)) {
    current.x += dx;
    resetLockTimer();
  }
}

/* ─── Buttons ─── */
startBtn.addEventListener('click', startGame);
resumeBtn.addEventListener('click', togglePause);

/* ─── Mobile controls ─── */
function addMobBtn(id, fn, repeat=false) {
  const btn = document.getElementById(id);
  if (!btn) return;
  let interval;
  btn.addEventListener('touchstart', e => {
    e.preventDefault();
    fn();
    if (repeat) interval = setInterval(fn, 80);
  }, { passive: false });
  btn.addEventListener('touchend', () => clearInterval(interval));
  btn.addEventListener('mousedown', () => { fn(); if (repeat) interval = setInterval(fn, 80); });
  btn.addEventListener('mouseup', () => clearInterval(interval));
}

addMobBtn('mob-left',  () => move(-1), true);
addMobBtn('mob-right', () => move(1),  true);
addMobBtn('mob-down',  softDrop, true);
addMobBtn('mob-up',    () => { if (gameRunning && !paused) tryRotateCW(current); });
addMobBtn('mob-ccw',   () => { if (gameRunning && !paused) tryRotateCCW(current); });
addMobBtn('mob-180',   () => { if (gameRunning && !paused) tryRotate180(current); });
addMobBtn('mob-drop',  hardDrop);
addMobBtn('mob-flip',  flipPiece);
addMobBtn('mob-hold',  holdPiece);

/* ─── Touch swipe gestures ─── */
let touchStartX = 0, touchStartY = 0;
canvas.addEventListener('touchstart', e => {
  touchStartX = e.touches[0].clientX;
  touchStartY = e.touches[0].clientY;
}, { passive: true });
canvas.addEventListener('touchend', e => {
  const dx = e.changedTouches[0].clientX - touchStartX;
  const dy = e.changedTouches[0].clientY - touchStartY;
  const adx = Math.abs(dx), ady = Math.abs(dy);

  if (adx < 10 && ady < 10) {
    tryRotateCW(current);   // tap = rotate
  } else if (adx > ady) {
    move(dx > 0 ? 1 : -1);
  } else {
    if (dy > 40) hardDrop();
    else if (dy < -30) flipPiece();
  }
}, { passive: true });

/* ─── Show start overlay ─── */
overlay.classList.remove('hidden');
elHiScore.textContent = hiScore;

/* ─── Dynamic canvas resize ─── */
function resizeCanvas() {
  const header   = document.querySelector('header');
  const mobCtrl  = document.getElementById('mobile-controls');
  const isMobile = window.innerWidth <= 520;

  const headerH  = header ? header.offsetHeight : 48;
  const mobH     = (isMobile && mobCtrl) ? mobCtrl.offsetHeight + 8 : 0;
  const padding  = 28; // top + bottom padding of #app

  const availH = window.innerHeight - headerH - mobH - padding;
  const availW = isMobile ? window.innerWidth - 24 : window.innerWidth - 340; // subtract panels

  // Cell size: fit both height and width
  const cellByH = Math.floor(availH / ROWS);
  const cellByW = Math.floor(availW / COLS);
  CELL = Math.max(18, Math.min(cellByH, cellByW, 40));

  const cw = CELL * COLS;
  const ch = CELL * ROWS;

  canvas.width  = cw;
  canvas.height = ch;
  canvas.style.width  = cw + 'px';
  canvas.style.height = ch + 'px';

  if (gameRunning && !paused && !gameOver) draw();
}

window.addEventListener('resize', resizeCanvas);
resizeCanvas();