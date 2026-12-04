/* Solitaire UI: layout, rendering, input, timer, saving. Rules live in engine.js. */
(function () {
  'use strict';

  const S = window.Solitaire;
  const Solver = window.SolitaireSolver;
  const { Game, suitOf, rankOf, isRed, isFoundationRef, isTableauRef, refIndex } = S;

  const SAVE_KEY = 'solitaire.save.v1';
  const SETTINGS_KEY = 'solitaire.settings.v1';
  const STATS_KEY = 'solitaire.stats.v1';

  const MIN_CARD_W = 32;
  const MAX_CARD_W = 128;
  const GAP_RATIO = 0.11;
  const ALL_TARGETS = S.FOUNDATION_REFS.concat(S.TABLEAU_REFS);

  const reducedMotionQuery = window.matchMedia ? window.matchMedia('(prefers-reduced-motion: reduce)') : null;
  const motionOK = () => !(reducedMotionQuery && reducedMotionQuery.matches);
  const moveMs = () => (motionOK() ? 240 : 0);

  // ---- DOM ----
  const $ = (sel) => document.querySelector(sel);
  const tableEl = $('#table');
  const boardEl = $('#board');
  const scoreEl = $('#score');
  const movesEl = $('#moves');
  const timeEl = $('#time');
  const btnNew = $('#btn-new');
  const btnUndo = $('#btn-undo');
  const btnHint = $('#btn-hint');
  const btnMenu = $('#btn-menu');
  const btnSolve = $('#btn-solve');
  const solutionBar = $('#solution-bar');
  const solStatus = $('#sol-status');
  const solBack = $('#sol-back');
  const solPlay = $('#sol-play');
  const solNext = $('#sol-next');
  const solExit = $('#sol-exit');
  const btnFinish = $('#btn-autofinish');
  const toastEl = $('#toast');
  const dlgMenu = $('#dlg-menu');
  const dlgConfirm = $('#dlg-confirm');
  const dlgWin = $('#dlg-win');

  // ---- State ----
  let game = null;
  let settings = loadJSON(SETTINGS_KEY, null);
  if (!settings || (settings.drawCount !== 1 && settings.drawCount !== 3)) settings = { drawCount: 1 };
  let stats = loadStats();

  let counted = false; // has this deal been counted in "played"?
  let timerActive = false; // a game is under way (first action taken, not yet won)
  let elapsedMs = 0;
  let runningSince = null;

  let L = null; // layout metrics
  let locOf = []; // card id -> { pile, index }
  let posOf = []; // card id -> { x, y }
  const cardEls = [];
  const slotEls = {};

  let press = null; // current pointer press / drag
  let lastTap = null;
  let lockUntil = 0; // input lock for timed animations (dealing, winning)
  let autoFinishing = false;
  let autoToken = 0;
  let celebrating = false;
  let hintTimer = 0;
  let toastTimer = 0;
  let dealTimers = [];
  let shuffling = false; // looking for a winnable deal; the board is locked meanwhile
  let shuffleToken = 0;
  // While a solution is playing, `game` is the replay and the player's game waits here:
  // { saved, actions, index, back: [snapshots], playing, timer }
  let viewing = null;

  // ---- Storage helpers ----
  function loadJSON(key, fallback) {
    try {
      const raw = localStorage.getItem(key);
      return raw ? JSON.parse(raw) : fallback;
    } catch (e) {
      return fallback;
    }
  }
  function saveJSON(key, value) {
    try {
      localStorage.setItem(key, JSON.stringify(value));
      return true;
    } catch (e) {
      return false;
    }
  }
  function loadStats() {
    const s = loadJSON(STATS_KEY, null) || {};
    const n = (v) => (Number.isInteger(v) && v >= 0 ? v : 0);
    return {
      played: n(s.played),
      won: Math.min(n(s.won), n(s.played)),
      bestTime: Number.isFinite(s.bestTime) && s.bestTime > 0 ? s.bestTime : null,
      bestScore: n(s.bestScore),
    };
  }

  function saveGame() {
    // Mid-shuffle there is nothing new to keep; during a solution, `game` is only the replay.
    if (!game || shuffling || viewing) return;
    const data = {
      v: 1,
      game: game.toJSON(),
      elapsedMs: currentElapsed(),
      timerActive,
      counted,
    };
    if (!saveJSON(SAVE_KEY, data)) {
      // Most likely out of space: keep the position, drop the undo history.
      data.game.history = [];
      saveJSON(SAVE_KEY, data);
    }
  }

  function loadGame() {
    const data = loadJSON(SAVE_KEY, null);
    if (!data || data.v !== 1) return false;
    const g = Game.fromJSON(data.game);
    if (!g || g.isWon()) return false;
    game = g;
    elapsedMs = Number.isFinite(data.elapsedMs) && data.elapsedMs >= 0 ? data.elapsedMs : 0;
    timerActive = !!data.timerActive;
    counted = !!data.counted;
    runningSince = timerActive && document.visibilityState !== 'hidden' ? Date.now() : null;
    return true;
  }

  // ---- Timer ----
  function currentElapsed() {
    return elapsedMs + (runningSince !== null ? Date.now() - runningSince : 0);
  }
  function pauseClock() {
    if (runningSince !== null) {
      elapsedMs += Date.now() - runningSince;
      runningSince = null;
    }
  }
  function resumeClock() {
    if (viewing) return; // the clock stays paused while a solution plays
    if (timerActive && runningSince === null && document.visibilityState !== 'hidden') runningSince = Date.now();
  }
  function formatTime(ms) {
    const total = Math.floor(ms / 1000);
    const h = Math.floor(total / 3600);
    const m = Math.floor((total % 3600) / 60);
    const s = total % 60;
    const ss = String(s).padStart(2, '0');
    return h > 0 ? h + ':' + String(m).padStart(2, '0') + ':' + ss : m + ':' + ss;
  }
  function updateClock() {
    const text = formatTime(currentElapsed());
    if (timeEl.textContent !== text) timeEl.textContent = text;
  }

  // ---- Building the DOM ----
  const suitUse = (id, cls) =>
    '<svg class="' + cls + '" viewBox="0 0 100 100" aria-hidden="true"><use href="#suit-' + S.SUIT_NAMES[suitOf(id)] + '"></use></svg>';

  // Pip centres as [x%, y%] of the card face.
  const PL = 29, PC = 50, PR = 71;
  const R4 = [25, 41.67, 58.33, 75];
  const PIPS = {
    2: [[PC, 25], [PC, 75]],
    3: [[PC, 25], [PC, 50], [PC, 75]],
    4: [[PL, 25], [PR, 25], [PL, 75], [PR, 75]],
    5: [[PL, 25], [PR, 25], [PC, 50], [PL, 75], [PR, 75]],
    6: [[PL, 25], [PR, 25], [PL, 50], [PR, 50], [PL, 75], [PR, 75]],
    7: [[PL, 25], [PR, 25], [PC, 37.5], [PL, 50], [PR, 50], [PL, 75], [PR, 75]],
    8: [[PL, 25], [PR, 25], [PC, 37.5], [PL, 50], [PR, 50], [PC, 62.5], [PL, 75], [PR, 75]],
    9: [[PL, R4[0]], [PR, R4[0]], [PL, R4[1]], [PR, R4[1]], [PC, 50], [PL, R4[2]], [PR, R4[2]], [PL, R4[3]], [PR, R4[3]]],
    10: [[PL, R4[0]], [PR, R4[0]], [PC, 33.33], [PL, R4[1]], [PR, R4[1]], [PL, R4[2]], [PR, R4[2]], [PC, 66.67], [PL, R4[3]], [PR, R4[3]]],
  };

  function frontHTML(id) {
    const r = rankOf(id);
    const label = S.RANK_LABELS[r];
    const corner = '<span class="rank">' + label + '</span>' + suitUse(id, 'csuit');
    let center = '';
    if (r === 1) {
      center = suitUse(id, 'ace');
    } else if (r <= 10) {
      center = PIPS[r]
        .map(([x, y]) =>
          suitUse(id, 'pip' + (y > 50 ? ' flip' : '')).replace('<svg ', '<svg style="left:' + x + '%;top:' + y + '%" ')
        )
        .join('');
    } else {
      center =
        '<div class="court"><svg class="emblem" viewBox="0 0 100 80" aria-hidden="true"><use href="#emblem-' +
        label.toLowerCase() + '"></use></svg><span class="letter">' + label + '</span>' + suitUse(id, 'court-suit') + '</div>';
    }
    return (
      '<div class="corner tl">' + corner + '</div>' + center +
      '<div class="corner br">' + corner + '</div>' + suitUse(id, 'big-suit')
    );
  }

  function buildBoard() {
    const slots = ['stock', 'waste'].concat(S.FOUNDATION_REFS, S.TABLEAU_REFS);
    for (const ref of slots) {
      const el = document.createElement('div');
      el.className = 'slot';
      el.dataset.pile = ref;
      if (isFoundationRef(ref)) el.textContent = 'A';
      else if (isTableauRef(ref)) el.textContent = 'K';
      else if (ref === 'stock') {
        el.innerHTML = '<svg class="recycle" viewBox="0 0 24 24" aria-hidden="true"><use href="#icon-recycle"></use></svg>';
      }
      el.setAttribute('aria-hidden', 'true');
      boardEl.appendChild(el);
      slotEls[ref] = el;
    }
    for (let id = 0; id < 52; id++) {
      const el = document.createElement('div');
      el.className = 'card';
      el.dataset.id = String(id);
      el.setAttribute('role', 'img');
      el.innerHTML =
        '<div class="card-inner"><div class="card-face card-front ' + (isRed(id) ? 'red' : 'black') + '">' +
        frontHTML(id) + '</div><div class="card-face card-back"></div></div>';
      el._t = '';
      el._up = null;
      boardEl.appendChild(el);
      cardEls.push(el);
    }
  }

  // ---- Layout ----
  function computeLayout() {
    const availW = tableEl.clientWidth;
    const availH = tableEl.clientHeight;
    let cw = Math.min(MAX_CARD_W, availW / (7 + 8 * GAP_RATIO), availH / 4.1);
    cw = Math.max(MIN_CARD_W, Math.floor(cw));
    const ch = Math.round(cw * 1.4);
    const gap = Math.max(4, Math.round(cw * GAP_RATIO));
    const rowW = 7 * cw + 6 * gap;
    const left = Math.max(gap, Math.floor((availW - rowW) / 2));
    const top = Math.max(8, Math.round(gap * 1.4));
    const tableauTop = top + ch + Math.max(gap, Math.round(ch * 0.14));
    const idx = Math.round(6 + 0.125 * cw);
    L = {
      availW,
      availH,
      cw,
      ch,
      gap,
      left,
      top,
      tableauTop,
      idx,
      downOff: Math.max(4, Math.round(ch * 0.085)),
      upOff: Math.max(Math.round(idx * 1.45), Math.round(ch * 0.25)),
      minUpOff: Math.round(idx * 1.25),
      fanOff: Math.round(cw * 0.4),
      // Leave room for the playback bar so it never covers the bottom cards.
      tableauMaxH: availH - tableauTop - gap - (viewing ? 70 : 0),
    };
    const st = boardEl.style;
    st.setProperty('--cw', cw + 'px');
    st.setProperty('--ch', ch + 'px');
    st.setProperty('--radius', Math.max(3, Math.round(cw * 0.07)) + 'px');
    st.setProperty('--idx', idx + 'px');
    boardEl.classList.toggle('compact', cw < 66);
  }

  const colX = (i) => L.left + i * (L.cw + L.gap);

  function slotXY(ref) {
    if (ref === 'stock') return { x: colX(0), y: L.top };
    if (ref === 'waste') return { x: colX(1), y: L.top };
    if (isFoundationRef(ref)) return { x: colX(3 + refIndex(ref)), y: L.top };
    return { x: colX(refIndex(ref)), y: L.tableauTop };
  }

  // Vertical spacing for a tableau column, squeezed if it would overflow.
  function columnSpacing(col) {
    let d = L.downOff;
    let u = L.upOff;
    const n = col.cards.length;
    if (n <= 1) return { d, u };
    const nd = col.down;
    const nu = n - 1 - nd;
    const maxH = L.tableauMaxH;
    if (L.ch + nd * d + nu * u <= maxH) return { d, u };
    const minD = Math.max(2, Math.round(L.ch * 0.035));
    if (nd > 0) {
      const dFit = (maxH - L.ch - nu * u) / nd;
      if (dFit >= minD) return { d: dFit, u };
      d = minD;
    }
    if (nu > 0) u = Math.max(L.minUpOff, (maxH - L.ch - nd * d) / nu);
    return { d, u };
  }

  // Where every card should be: { x, y, z, up } plus its pile/index.
  function computePositions() {
    const pos = new Array(52);
    const loc = new Array(52);
    let bottom = 0;

    const s = slotXY('stock');
    // `buried` = completely hidden under the card above it in the same spot.
    game.stock.forEach((id, i) => {
      pos[id] = { x: s.x, y: s.y, z: 10 + i, up: false, buried: i < game.stock.length - 1 };
      loc[id] = { pile: 'stock', index: i };
    });

    const w = slotXY('waste');
    const fan = game.drawCount === 3 ? Math.min(game.wasteFan, game.waste.length) : Math.min(1, game.waste.length);
    const base = game.waste.length - fan;
    game.waste.forEach((id, i) => {
      const x = w.x + (i > base ? (i - base) * L.fanOff : 0);
      pos[id] = { x, y: w.y, z: 100 + i, up: true, buried: i < base };
      loc[id] = { pile: 'waste', index: i };
    });

    game.foundations.forEach((f, fi) => {
      const p = slotXY(S.FOUNDATION_REFS[fi]);
      f.forEach((id, i) => {
        pos[id] = { x: p.x, y: p.y, z: 200 + i, up: true, buried: i < f.length - 1 };
        loc[id] = { pile: S.FOUNDATION_REFS[fi], index: i };
      });
    });

    game.tableau.forEach((col, ti) => {
      const p = slotXY(S.TABLEAU_REFS[ti]);
      const sp = columnSpacing(col);
      let y = p.y;
      col.cards.forEach((id, i) => {
        const up = i >= col.down;
        pos[id] = { x: p.x, y: Math.round(y), z: 300 + i, up };
        loc[id] = { pile: S.TABLEAU_REFS[ti], index: i };
        y += up ? sp.u : sp.d;
      });
      const last = col.cards.length ? pos[col.cards[col.cards.length - 1]].y : p.y;
      bottom = Math.max(bottom, last + L.ch);
    });

    return { pos, loc, bottom };
  }

  const transformFor = (x, y, rot) => 'translate(' + x + 'px, ' + y + 'px) rotate(' + (rot || 0) + 'deg)';

  // Keeps moving cards above everything else until they land.
  function setZ(el, z, flying, delay) {
    const now = performance.now();
    if (flying) el._landAt = now + (delay || 0) + moveMs() + 40;
    clearTimeout(el._zTimer);
    if (el._landAt && el._landAt > now) {
      el.style.zIndex = String(1000 + z);
      el._zTimer = setTimeout(() => {
        el.style.zIndex = String(z);
        el._landAt = 0;
      }, el._landAt - now);
    } else {
      el._landAt = 0;
      el.style.zIndex = String(z);
    }
  }

  function render(opts) {
    opts = opts || {};
    const animate = opts.animate !== false && motionOK();
    const delays = opts.delays || null;
    const { pos, loc, bottom } = computePositions();
    locOf = loc;
    posOf = pos;

    if (!animate) boardEl.classList.add('no-anim');

    for (let id = 0; id < 52; id++) {
      const el = cardEls[id];
      const p = pos[id];
      const l = loc[id];
      const delay = delays && delays.has(id) ? delays.get(id) : 0;
      el.style.setProperty('--delay', delay + 'ms');
      if (el._up !== p.up) {
        el.classList.toggle('face-up', p.up);
        el.setAttribute('aria-label', p.up ? S.cardName(id) : 'Face-down card');
        el._up = p.up;
      }
      const movable = l.pile !== 'stock' && !!game.getRun(l.pile, l.index);
      el.classList.toggle('grabbable', movable);
      el.classList.toggle('drawable', l.pile === 'stock');
      el.classList.toggle('buried', !!p.buried);
      const t = transformFor(p.x, p.y, 0);
      const moved = el._t !== t;
      if (moved) {
        el.style.transform = t;
        el._t = t;
      }
      setZ(el, p.z, moved && animate, delay);
    }

    placeSlots();
    const stockSlot = slotEls.stock;
    stockSlot.classList.toggle('can-recycle', game.stock.length === 0 && game.waste.length > 0);
    stockSlot.classList.toggle('is-empty', game.stock.length === 0 && game.waste.length === 0);

    boardEl.style.height = Math.max(L.availH, Math.ceil(bottom + L.gap)) + 'px';

    if (!animate) {
      void boardEl.offsetWidth; // apply positions before transitions come back
      boardEl.classList.remove('no-anim');
    }
    updateHud();
  }

  function placeSlots() {
    for (const ref in slotEls) {
      const p = slotXY(ref);
      slotEls[ref].style.transform = 'translate(' + p.x + 'px, ' + p.y + 'px)';
    }
  }

  function updateHud() {
    scoreEl.textContent = String(game.score);
    movesEl.textContent = String(game.moves);
    updateClock();
    const busy = isBusy();
    btnUndo.disabled = busy || !game.canUndo();
    btnHint.disabled = busy || game.isWon();
    btnFinish.hidden = busy || !game.canAutoFinish();
    btnSolve.disabled = busy || game.isWon();
  }

  function isBusy() {
    return !!viewing || shuffling || autoFinishing || celebrating || performance.now() < lockUntil;
  }

  // ---- Feedback ----
  function toast(message, ms) {
    toastEl.textContent = message;
    toastEl.classList.add('show');
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => toastEl.classList.remove('show'), ms || 2600);
  }

  function shake(ids) {
    for (const id of ids) {
      const el = cardEls[id];
      el.classList.remove('shake');
      void el.offsetWidth;
      el.classList.add('shake');
      setTimeout(() => el.classList.remove('shake'), 360);
    }
  }

  function clearHint() {
    clearTimeout(hintTimer);
    boardEl.querySelectorAll('.hint').forEach((el) => el.classList.remove('hint'));
  }

  function pileTopEl(ref) {
    const p = game.pile(ref);
    return p.length ? cardEls[p[p.length - 1]] : slotEls[ref];
  }

  function showHint() {
    if (isBusy() || game.isWon()) return;
    clearHint();
    const h = game.getHint();
    if (!h) {
      toast('No useful moves left. Undo some moves, or press Solution to watch a way to win.', 3800);
      return;
    }
    let els;
    if (h.type === 'draw') {
      els = [pileTopEl('stock')];
      toast('Turn over a card from the stock.');
    } else if (h.type === 'recycle') {
      els = [slotEls.stock];
      toast('Click the empty stock to turn the waste pile back over.');
    } else {
      els = game.getRun(h.from, h.index).map((id) => cardEls[id]);
      els.push(pileTopEl(h.to));
    }
    void boardEl.offsetWidth;
    els.forEach((el) => el.classList.add('hint'));
    hintTimer = setTimeout(clearHint, 1900);
  }

  // ---- Game flow ----
  function randomSeed() {
    try {
      const a = new Uint32Array(1);
      crypto.getRandomValues(a);
      return a[0];
    } catch (e) {
      return Math.floor(Math.random() * 4294967296) >>> 0;
    }
  }

  function cancelPress() {
    if (!press) return;
    const p = press;
    press = null;
    if (p.dragging) endDragVisuals(p);
  }

  function stopAsyncWork() {
    autoToken++;
    shuffleToken++;
    shuffling = false;
    autoFinishing = false;
    celebrating = false;
    dealTimers.forEach(clearTimeout);
    dealTimers = [];
    lockUntil = 0;
  }

  function stockTransform() {
    const s = slotXY('stock');
    return transformFor(s.x, s.y, 0);
  }

  // Puts every card face down on the stock straight away (no animation).
  function snapToStock() {
    const stockT = stockTransform();
    boardEl.classList.add('no-anim');
    cardEls.forEach((el, id) => {
      clearTimeout(el._zTimer);
      el._landAt = 0;
      el.style.setProperty('--delay', '0ms');
      el.classList.remove('face-up');
      el._up = false;
      el.style.transform = stockT;
      el._t = stockT;
      el.style.zIndex = String(10 + id);
    });
    placeSlots();
    boardEl.style.height = L.availH + 'px';
    void boardEl.offsetWidth;
    boardEl.classList.remove('no-anim');
  }

  // Slides every card back onto the stock, face down. Returns how long that takes.
  function gatherToStock() {
    const stockT = stockTransform();
    if (cardEls.every((el) => el._t === stockT && !el._up)) return 0;
    if (!motionOK()) {
      snapToStock();
      return 0;
    }
    cardEls.forEach((el, id) => {
      el.style.setProperty('--delay', '0ms');
      el.classList.remove('face-up');
      el._up = false;
      el.style.transform = stockT;
      el._t = stockT;
      setZ(el, 10 + id, true, 0);
    });
    return 380;
  }

  // Starts a new game. Without a seed, it first searches for a deal that can
  // be won (see solver.js), a few milliseconds at a time so the page stays
  // responsive. With a seed (restarting a deal) it deals that seed again.
  function newDeal(drawCount, seed) {
    cancelPress();
    stopAsyncWork();
    clearHint();
    if (dlgWin.open) dlgWin.close();
    pauseClock();
    timerActive = false; // the current game is being replaced
    shuffling = true;
    const token = ++shuffleToken;
    updateHud();
    const settledAt = performance.now() + gatherToStock();
    const deal = (found) => {
      if (token !== shuffleToken) return;
      const wait = settledAt - performance.now();
      if (wait > 0) {
        dealTimers.push(setTimeout(() => deal(found), wait));
        return;
      }
      shuffling = false;
      startNewGame(found, drawCount);
    };
    if (seed !== undefined) deal(seed);
    else findWinnableSeed(drawCount, token, deal);
  }

  function findWinnableSeed(drawCount, token, onFound) {
    let seed = randomSeed();
    let search = new Solver.Search(Game.deal(seed, drawCount));
    let workMs = 0; // time spent searching, not counting gaps between slices
    let noticeShown = false;
    const work = () => {
      if (token !== shuffleToken) return;
      const sliceStart = performance.now();
      while (performance.now() - sliceStart < 12) {
        const status = search.step(1000);
        if (status === 'solved' && Solver.replay(seed, drawCount, search.solution)) {
          if (noticeShown) toastEl.classList.remove('show');
          onFound(seed);
          return;
        }
        if (status !== 'running') {
          seed = randomSeed();
          search = new Solver.Search(Game.deal(seed, drawCount));
        }
      }
      workMs += performance.now() - sliceStart;
      if (workMs > 15000) {
        // Practically unreachable (about 7 in 10 deals pass); never leave the player stuck.
        onFound(seed);
        toast("Couldn't confirm this deal can be won.", 4000);
        return;
      }
      if (!noticeShown && workMs > 500) {
        noticeShown = true;
        toast('Finding a deal that can be won…', 15000);
      }
      dealTimers.push(setTimeout(work, 0));
    };
    work();
  }

  function startNewGame(seed, drawCount) {
    cancelPress();
    stopAsyncWork();
    clearHint();
    if (dlgWin.open) dlgWin.close();
    game = Game.deal(seed, drawCount);
    elapsedMs = 0;
    runningSince = null;
    timerActive = false;
    counted = false;
    lastTap = null;
    saveGame();
    animateDeal();
  }

  // Deal order: row by row across the columns, like dealing by hand.
  function dealOrder() {
    const order = [];
    for (let row = 0; row < 7; row++) {
      for (let c = row; c < 7; c++) order.push(game.tableau[c].cards[row]);
    }
    return order;
  }

  function animateDeal() {
    if (!motionOK()) {
      render({ animate: false });
      return;
    }
    const order = dealOrder();
    const gatherMs = gatherToStock();
    const step = 32;
    lockUntil = performance.now() + gatherMs + order.length * step + 380;
    updateHud();

    dealTimers.push(
      setTimeout(() => {
        const delays = new Map();
        order.forEach((id, k) => delays.set(id, k * step));
        render({ delays });
        dealTimers.push(
          setTimeout(() => {
            cardEls.forEach((el) => el.style.setProperty('--delay', '0ms'));
            updateHud();
          }, order.length * step + 400)
        );
      }, gatherMs)
    );
  }

  function noteFirstAction() {
    if (!timerActive) {
      timerActive = true;
      resumeClock();
    }
    if (!counted) {
      counted = true;
      stats.played += 1;
      saveJSON(STATS_KEY, stats);
    }
  }

  function afterAction() {
    noteFirstAction();
    clearHint();
    render();
    if (game.isWon()) onWin();
    else saveGame();
  }

  function doDraw() {
    if (isBusy() || game.isWon()) return;
    cancelPress();
    if (!game.draw()) return;
    afterAction();
  }

  function doMove(from, index, to) {
    if (!game.move(from, index, to)) {
      render();
      return false;
    }
    afterAction();
    return true;
  }

  function doUndo() {
    if (isBusy() || !game.canUndo()) return;
    cancelPress();
    game.undo();
    clearHint();
    lastTap = null;
    render();
    saveGame();
  }

  function startAutoFinish() {
    if (isBusy() || !game.canAutoFinish()) return;
    cancelPress();
    clearHint();
    autoFinishing = true;
    const token = ++autoToken;
    updateHud();
    const step = () => {
      if (token !== autoToken) return;
      const m = game.nextAutoFinishMove();
      if (!m) {
        autoFinishing = false;
        render();
        saveGame();
        return;
      }
      game.move(m.from, m.index, m.to);
      if (game.isWon()) {
        autoFinishing = false;
        afterAction();
        return;
      }
      afterAction();
      setTimeout(step, motionOK() ? 85 : 0);
    };
    step();
  }

  function onWin() {
    pauseClock();
    timerActive = false;
    const time = elapsedMs;
    const firstWin = stats.won === 0;
    const bestTime = stats.bestTime === null || time < stats.bestTime;
    const bestScore = game.score > stats.bestScore;
    stats.won += 1;
    if (bestTime) stats.bestTime = time;
    if (bestScore) stats.bestScore = game.score;
    saveJSON(STATS_KEY, stats);
    saveGame();

    $('#win-time').textContent = formatTime(time);
    $('#win-moves').textContent = String(game.moves);
    $('#win-score').textContent = String(game.score);
    let note = '';
    if (firstWin) note = 'Your first win.';
    else if (bestTime && bestScore) note = 'New best time and high score.';
    else if (bestTime) note = 'New best time.';
    else if (bestScore) note = 'New high score.';
    $('#win-note').textContent = note;
    $('#win-note').hidden = !note;

    celebrating = true;
    updateHud();
    const token = autoToken;
    setTimeout(() => {
      if (token !== autoToken) return;
      const ringMs = celebrate();
      setTimeout(() => {
        if (token !== autoToken) return;
        celebrating = false;
        updateHud();
        openDialog(dlgWin);
      }, ringMs);
    }, moveMs() + 120);
  }

  // Win flourish: the finished deck fans out into a ring, suits alternating.
  function celebrate() {
    if (!motionOK()) return 0;
    const cx = L.availW / 2;
    const cy = Math.min(L.availH, boardEl.offsetHeight) / 2;
    const radius = Math.max(L.cw * 1.2, Math.min(L.availW, L.availH) / 2 - L.ch * 0.75);
    let i = 0;
    for (let r = 0; r < 13; r++) {
      for (let f = 0; f < 4; f++) {
        const id = game.foundations[f][r];
        const a = (i / 52) * Math.PI * 2;
        const x = Math.round(cx + radius * Math.sin(a) - L.cw / 2);
        const y = Math.round(cy - radius * Math.cos(a) - L.ch / 2);
        const el = cardEls[id];
        const t = transformFor(x, y, Math.round((a * 180) / Math.PI));
        el.style.setProperty('--delay', i * 14 + 'ms');
        el.style.transform = t;
        el._t = t;
        clearTimeout(el._zTimer);
        el._landAt = 0;
        el.style.zIndex = String(2000 + i);
        i++;
      }
    }
    return 52 * 14 + 450;
  }

  // ---- Dialogs ----
  function openDialog(dlg) {
    if (dlg.open) return;
    if (typeof dlg.showModal === 'function') dlg.showModal();
    else dlg.setAttribute('open', '');
  }
  function anyDialogOpen() {
    return dlgMenu.open || dlgConfirm.open || dlgWin.open;
  }

  let confirmAction = null;
  function confirmThen(title, text, okLabel, action) {
    $('#confirm-title').textContent = title;
    $('#confirm-text').textContent = text;
    $('#confirm-ok').textContent = okLabel;
    confirmAction = action;
    dlgConfirm.returnValue = '';
    openDialog(dlgConfirm);
  }
  dlgConfirm.addEventListener('close', () => {
    const action = confirmAction;
    confirmAction = null;
    if (dlgConfirm.returnValue === 'ok' && action) action();
  });

  dlgWin.addEventListener('close', () => {
    if (dlgWin.returnValue === 'again') newDeal(settings.drawCount);
    dlgWin.returnValue = '';
  });

  function gameInProgress() {
    return timerActive && !game.isWon();
  }

  function requestNewGame() {
    if (viewing) exitSolution();
    if (anyDialogOpen()) return;
    if (gameInProgress()) {
      confirmThen('Start a new game?', 'Your current game will be lost.', 'New game', () =>
        newDeal(settings.drawCount)
      );
    } else {
      newDeal(settings.drawCount);
    }
  }

  function openMenu() {
    if (viewing) exitSolution();
    if (anyDialogOpen()) return;
    cancelPress();
    dlgMenu.querySelectorAll('input[name="draw"]').forEach((input) => {
      input.checked = Number(input.value) === settings.drawCount;
    });
    updateDrawNote();
    renderStats();
    openDialog(dlgMenu);
  }

  function updateDrawNote() {
    const note = $('#draw-note');
    if (game && settings.drawCount !== game.drawCount) {
      note.textContent =
        'This game draws ' + (game.drawCount === 1 ? 'one card' : 'three cards') +
        '. Your choice applies from the next game.';
      note.hidden = false;
    } else {
      note.hidden = true;
    }
  }

  function renderStats() {
    $('#st-played').textContent = String(stats.played);
    $('#st-won').textContent = String(stats.won);
    $('#st-rate').textContent = stats.played ? Math.round((stats.won / stats.played) * 100) + '%' : '–';
    $('#st-time').textContent = stats.bestTime ? formatTime(stats.bestTime) : '–';
    $('#st-score').textContent = stats.won ? String(stats.bestScore) : '–';
  }

  dlgMenu.addEventListener('change', (e) => {
    if (e.target.name !== 'draw') return;
    const value = Number(e.target.value) === 3 ? 3 : 1;
    settings.drawCount = value;
    saveJSON(SETTINGS_KEY, settings);
    if (shuffling || (!gameInProgress() && !game.isWon() && game.drawCount !== value)) {
      // Nothing played yet in this deal, so switch straight away.
      newDeal(value);
    }
    updateDrawNote();
  });

  dlgMenu.addEventListener('click', (e) => {
    if (e.target.closest('[data-close]')) dlgMenu.close();
    // Clicking the backdrop (outside the sheet) closes it too.
    if (e.target === dlgMenu) {
      const r = dlgMenu.getBoundingClientRect();
      const inside = e.clientX >= r.left && e.clientX <= r.right && e.clientY >= r.top && e.clientY <= r.bottom;
      if (!inside) dlgMenu.close();
    }
  });

  $('#btn-restart').addEventListener('click', () => {
    dlgMenu.close();
    if (shuffling) return; // a new deal is already on its way
    // Same cards and same draw mode, so the deal is still one that can be won.
    newDeal(game.drawCount, game.seed);
    toast('Deal restarted.');
  });

  $('#btn-reset-stats').addEventListener('click', () => {
    dlgMenu.close();
    confirmThen('Reset your record?', 'Games played, wins, best time and high score will go back to zero.', 'Reset record', () => {
      stats = { played: 0, won: 0, bestTime: null, bestScore: 0 };
      // The current deal no longer counts as played until its next move.
      counted = false;
      saveJSON(STATS_KEY, stats);
      saveGame();
      toast('Record reset.');
    });
  });

  // ---- Solution playback ----
  // Replays a winning line for the current deal from its first move. The
  // player's game is set aside untouched (clock paused, nothing saved over
  // it) and comes back exactly as it was.
  function showSolution() {
    if (isBusy() || anyDialogOpen() || game.isWon()) return;
    const actions = Solver.findSolutionActions(game.seed, game.drawCount);
    if (!actions) {
      toast("Couldn't find a way to win this deal.", 3400);
      return;
    }
    cancelPress();
    clearHint();
    saveGame(); // make sure the player's game and clock are stored first
    pauseClock();
    viewing = { saved: game, actions, index: 0, back: [], playing: true, timer: 0 };
    game = Game.deal(game.seed, game.drawCount);
    solutionBar.hidden = false;
    document.body.classList.add('viewing-solution');
    computeLayout();
    render();
    updateSolutionBar();
    scheduleSolutionStep(900); // a moment to see the starting deal
  }

  function exitSolution() {
    const v = viewing;
    if (!v) return;
    clearTimeout(v.timer);
    viewing = null;
    game = v.saved;
    solutionBar.hidden = true;
    document.body.classList.remove('viewing-solution');
    lastTap = null;
    computeLayout();
    render();
    resumeClock();
    updateClock();
    btnSolve.focus({ preventScroll: true });
  }

  // Applies (dir 1) or takes back (dir -1) one action without autoplaying.
  function applySolutionAction(dir) {
    const v = viewing;
    if (!v) return false;
    if (dir < 0) {
      if (!v.back.length) return false;
      game.applySnapshot(v.back.pop());
      v.index--;
    } else {
      if (v.index >= v.actions.length) return false;
      const a = v.actions[v.index];
      const snap = game.snapshot();
      const ok = a.type === 'draw' ? game.draw() : game.move(a.from, a.index, a.to);
      if (!ok) return false; // cannot happen: the actions were checked against these rules
      v.back.push(snap);
      v.index++;
    }
    render();
    updateSolutionBar();
    return true;
  }

  function solutionStep(dir) {
    if (!viewing) return;
    setSolutionPlaying(false);
    applySolutionAction(dir);
  }

  function scheduleSolutionStep(delay) {
    const v = viewing;
    clearTimeout(v.timer);
    if (!v.playing) return;
    v.timer = setTimeout(() => {
      if (viewing !== v || !v.playing) return;
      if (!applySolutionAction(1) || v.index >= v.actions.length) {
        v.playing = false;
        updateSolutionBar();
        return;
      }
      scheduleSolutionStep(v.actions[v.index].type === 'draw' ? 300 : 520);
    }, motionOK() ? delay : Math.max(delay, 600));
  }

  function setSolutionPlaying(on) {
    const v = viewing;
    if (!v) return;
    if (on && v.index >= v.actions.length) {
      // Finished: play again from the top.
      game.applySnapshot(v.back[0]);
      v.back = [];
      v.index = 0;
      render();
    }
    v.playing = on;
    updateSolutionBar();
    if (on) scheduleSolutionStep(250);
    else clearTimeout(v.timer);
  }

  function updateSolutionBar() {
    const v = viewing;
    if (!v) return;
    const done = v.index >= v.actions.length;
    solStatus.textContent = done ? 'Won in ' + v.actions.length + ' moves' : 'Move ' + v.index + ' of ' + v.actions.length;
    solBack.disabled = v.index === 0;
    solNext.disabled = done;
    const label = v.playing ? 'Pause' : done ? 'Play again from the start' : 'Play';
    solPlay.classList.toggle('paused', !v.playing);
    solPlay.setAttribute('aria-label', label);
    solPlay.title = label + ' (Space)';
  }

  // ---- Pointer input ----
  function pileRect(ref) {
    const p = slotXY(ref);
    if (isTableauRef(ref)) {
      const boardH = boardEl.offsetHeight || L.availH;
      return { x: p.x, y: p.y, w: L.cw, h: Math.max(L.ch, boardH - p.y) };
    }
    return { x: p.x, y: p.y, w: L.cw, h: L.ch };
  }

  function overlapArea(x, y, w, h, r) {
    const ox = Math.min(x + w, r.x + r.w) - Math.max(x, r.x);
    const oy = Math.min(y + h, r.y + r.h) - Math.max(y, r.y);
    return ox > 0 && oy > 0 ? ox * oy : 0;
  }

  function findDropTarget(p, x, y) {
    let best = null;
    let bestArea = 0;
    for (const ref of ALL_TARGETS) {
      if (ref === p.pile || !game.canMove(p.pile, p.index, ref)) continue;
      const area = overlapArea(x, y, L.cw, L.ch, pileRect(ref));
      if (area > bestArea) {
        bestArea = area;
        best = ref;
      }
    }
    return best;
  }

  let targetEl = null;
  function setTargetHighlight(ref) {
    const el = ref ? pileTopEl(ref) : null;
    if (el === targetEl) return;
    if (targetEl) targetEl.classList.remove('target');
    targetEl = el;
    if (el) el.classList.add('target');
  }

  // What sits under a point, judged by where cards belong rather than where
  // they are drawn, so a click never lands on a card that is still animating.
  function hitTest(clientX, clientY) {
    const r = boardEl.getBoundingClientRect();
    const x = clientX - r.left;
    const y = clientY - r.top;
    let best = -1;
    for (let id = 0; id < 52; id++) {
      const p = posOf[id];
      if (x >= p.x && x < p.x + L.cw && y >= p.y && y < p.y + L.ch && (best === -1 || p.z > posOf[best].z)) best = id;
    }
    if (best !== -1) return { card: best };
    const s = slotXY('stock');
    if (x >= s.x && x < s.x + L.cw && y >= s.y && y < s.y + L.ch) return { stock: true };
    return null;
  }

  function onPointerDown(e) {
    if (press || isBusy() || anyDialogOpen() || game.isWon()) return;
    if (e.pointerType === 'mouse' && e.button !== 0) return;
    const hit = hitTest(e.clientX, e.clientY);
    let p = null;
    if (hit && hit.card !== undefined) {
      const id = hit.card;
      const l = locOf[id];
      if (l.pile === 'stock') p = { kind: 'stock' };
      else {
        const ids = game.getRun(l.pile, l.index);
        if (ids) p = { kind: 'card', pile: l.pile, index: l.index, ids };
      }
    } else if (hit && hit.stock) {
      p = { kind: 'stock' };
    }
    if (!p) return;
    e.preventDefault();
    p.pointerId = e.pointerId;
    p.x0 = e.clientX;
    p.y0 = e.clientY;
    p.dragging = false;
    p.target = null;
    press = p;
    try {
      boardEl.setPointerCapture(e.pointerId);
    } catch (err) {
      /* capture is a nicety; dragging still works without it */
    }
  }

  function startDrag(p) {
    p.dragging = true;
    p.els = p.ids.map((id) => cardEls[id]);
    p.base = p.ids.map((id) => ({ x: posOf[id].x, y: posOf[id].y }));
    p.els.forEach((el, i) => {
      clearTimeout(el._zTimer);
      el._landAt = 0;
      el.classList.add('dragging');
      el.style.zIndex = String(5000 + i);
    });
    document.body.classList.add('is-dragging');
    clearHint();
  }

  function endDragVisuals(p) {
    p.els.forEach((el) => el.classList.remove('dragging'));
    document.body.classList.remove('is-dragging');
    setTargetHighlight(null);
  }

  function onPointerMove(e) {
    const p = press;
    if (!p || e.pointerId !== p.pointerId || p.kind !== 'card') return;
    const dx = e.clientX - p.x0;
    const dy = e.clientY - p.y0;
    if (!p.dragging) {
      const threshold = e.pointerType === 'mouse' ? 4 : 8;
      if (dx * dx + dy * dy < threshold * threshold) return;
      startDrag(p);
    }
    p.els.forEach((el, i) => {
      const t = transformFor(p.base[i].x + dx, p.base[i].y + dy, 0);
      el.style.transform = t;
      el._t = t;
    });
    p.target = findDropTarget(p, p.base[0].x + dx, p.base[0].y + dy);
    setTargetHighlight(p.target);
  }

  function onPointerUp(e) {
    const p = press;
    if (!p || e.pointerId !== p.pointerId) return;
    press = null;
    if (p.kind === 'stock') {
      const moved = Math.hypot(e.clientX - p.x0, e.clientY - p.y0);
      if (moved < 24) doDraw();
      return;
    }
    if (p.dragging) {
      endDragVisuals(p);
      if (p.target) doMove(p.pile, p.index, p.target);
      else render(); // slide back
      return;
    }
    handleTap(p, e);
  }

  function onPointerCancel(e) {
    if (!press || e.pointerId !== press.pointerId) return;
    const wasDragging = press.dragging;
    cancelPress();
    if (wasDragging) render();
  }

  function handleTap(p, e) {
    // The second click of a double-click lands where the first card used to
    // be; ignore it so it doesn't also move the card underneath.
    const now = performance.now();
    if (lastTap && now - lastTap.t < 380 && Math.hypot(e.clientX - lastTap.x, e.clientY - lastTap.y) < 14) {
      lastTap = null;
      return;
    }
    if (isFoundationRef(p.pile)) return; // drag to take a card back off a foundation
    const to = game.findSmartMove(p.pile, p.index);
    if (to && doMove(p.pile, p.index, to)) {
      lastTap = { t: now, x: e.clientX, y: e.clientY };
    } else {
      shake(p.ids);
    }
  }

  boardEl.addEventListener('pointerdown', onPointerDown);
  boardEl.addEventListener('pointermove', onPointerMove);
  boardEl.addEventListener('pointerup', onPointerUp);
  boardEl.addEventListener('pointercancel', onPointerCancel);
  boardEl.addEventListener('lostpointercapture', onPointerCancel);
  boardEl.addEventListener('contextmenu', (e) => e.preventDefault());
  boardEl.addEventListener('dragstart', (e) => e.preventDefault());

  // ---- Buttons and keys ----
  btnNew.addEventListener('click', requestNewGame);
  btnUndo.addEventListener('click', doUndo);
  btnHint.addEventListener('click', showHint);
  btnMenu.addEventListener('click', openMenu);
  btnSolve.addEventListener('click', showSolution);
  solBack.addEventListener('click', () => solutionStep(-1));
  solNext.addEventListener('click', () => solutionStep(1));
  solPlay.addEventListener('click', () => viewing && setSolutionPlaying(!viewing.playing));
  solExit.addEventListener('click', exitSolution);
  btnFinish.addEventListener('click', startAutoFinish);

  document.addEventListener('keydown', (e) => {
    if (anyDialogOpen() || e.defaultPrevented) return;
    const key = e.key.toLowerCase();
    if (viewing) {
      if (e.metaKey || e.ctrlKey || e.altKey) return;
      if (key === 'escape' || key === 's') exitSolution();
      else if (key === 'arrowright') solutionStep(1);
      else if (key === 'arrowleft') solutionStep(-1);
      else if (key === ' ' && !e.target.closest('button')) {
        e.preventDefault();
        setSolutionPlaying(!viewing.playing);
      }
      return;
    }
    if ((e.metaKey || e.ctrlKey) && !e.shiftKey && !e.altKey && key === 'z') {
      e.preventDefault();
      doUndo();
      return;
    }
    if (e.metaKey || e.ctrlKey || e.altKey || e.repeat) return;
    if (key === 'u') doUndo();
    else if (key === 'd') doDraw();
    else if (key === 'h') showHint();
    else if (key === 'n') requestNewGame();
    else if (key === 's') showSolution();
  });

  // ---- Window events ----
  let resizeFrame = 0;
  function relayout() {
    cancelAnimationFrame(resizeFrame);
    resizeFrame = requestAnimationFrame(() => {
      const w = tableEl.clientWidth;
      const h = tableEl.clientHeight;
      if (L && w === L.availW && h === L.availH) return;
      if (press && press.dragging) {
        cancelPress();
      }
      computeLayout();
      if (shuffling) snapToStock();
      else if (!celebrating) render({ animate: false });
    });
  }
  if (typeof ResizeObserver === 'function') new ResizeObserver(relayout).observe(tableEl);
  window.addEventListener('resize', relayout);

  document.addEventListener('visibilitychange', () => {
    if (document.visibilityState === 'hidden') {
      pauseClock();
      saveGame();
    } else {
      resumeClock();
      updateClock();
    }
  });
  window.addEventListener('pagehide', saveGame);

  setInterval(updateClock, 500);

  // ---- Start ----
  buildBoard();
  computeLayout();
  if (loadGame()) {
    render({ animate: false });
  } else {
    // A placeholder keeps the score bar valid while the first winnable deal
    // is found; it is never shown face up, played or saved.
    game = Game.deal(randomSeed(), settings.drawCount);
    snapToStock();
    newDeal(settings.drawCount);
  }
})();
