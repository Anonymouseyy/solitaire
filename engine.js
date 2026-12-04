/*
 * Klondike solitaire rules. No DOM access here, so the same file runs in the
 * browser (window.Solitaire) and in Node (module.exports) for testing.
 *
 * Cards are integers 0..51: suit = floor(id / 13), rank = id % 13 + 1.
 * Pile references are strings: 'stock', 'waste', 'f0'..'f3', 't0'..'t6'.
 * In every pile array the LAST element is the top card.
 * A tableau column is { down, cards }: the first `down` cards are face down,
 * the rest are face up (face-down cards are always at the bottom).
 */
(function (root) {
  'use strict';

  const SUIT_NAMES = ['spades', 'hearts', 'diamonds', 'clubs'];
  const RANK_LABELS = ['', 'A', '2', '3', '4', '5', '6', '7', '8', '9', '10', 'J', 'Q', 'K'];
  const RANK_NAMES = ['', 'Ace', '2', '3', '4', '5', '6', '7', '8', '9', '10', 'Jack', 'Queen', 'King'];

  const SCORE = {
    WASTE_TO_TABLEAU: 5,
    TO_FOUNDATION: 10,
    REVEAL: 5,
    FOUNDATION_TO_TABLEAU: -15,
    RECYCLE_DRAW1: -100,
    RECYCLE_DRAW3: -20,
  };

  const MAX_HISTORY = 5000;
  const FOUNDATION_REFS = ['f0', 'f1', 'f2', 'f3'];
  const TABLEAU_REFS = ['t0', 't1', 't2', 't3', 't4', 't5', 't6'];

  const suitOf = (id) => Math.floor(id / 13);
  const rankOf = (id) => (id % 13) + 1;
  const isRed = (id) => {
    const s = suitOf(id);
    return s === 1 || s === 2;
  };
  const cardName = (id) => RANK_NAMES[rankOf(id)] + ' of ' + SUIT_NAMES[suitOf(id)];

  const isFoundationRef = (ref) => typeof ref === 'string' && /^f[0-3]$/.test(ref);
  const isTableauRef = (ref) => typeof ref === 'string' && /^t[0-6]$/.test(ref);
  const refIndex = (ref) => Number(ref.slice(1));

  // Can card `id` sit on face-up tableau card `below`?
  const fitsOnTableauCard = (id, below) =>
    isRed(id) !== isRed(below) && rankOf(id) === rankOf(below) - 1;

  // Small, fast, seedable PRNG (mulberry32) so a deal can be replayed.
  function mulberry32(seed) {
    let a = seed | 0;
    return function () {
      a = (a + 0x6d2b79f5) | 0;
      let t = Math.imul(a ^ (a >>> 15), a | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  function shuffledDeck(seed) {
    const rand = mulberry32(seed);
    const deck = [];
    for (let i = 0; i < 52; i++) deck.push(i);
    for (let i = 51; i > 0; i--) {
      const j = Math.floor(rand() * (i + 1));
      const tmp = deck[i];
      deck[i] = deck[j];
      deck[j] = tmp;
    }
    return deck;
  }

  const isInt = (n, min, max) => Number.isInteger(n) && n >= min && n <= max;

  // Checks that a plain object describes a legal, complete position.
  function validSnapshot(s) {
    if (!s || typeof s !== 'object') return false;
    if (!Array.isArray(s.stock) || !Array.isArray(s.waste)) return false;
    if (!Array.isArray(s.foundations) || s.foundations.length !== 4) return false;
    if (!Array.isArray(s.tableau) || s.tableau.length !== 7) return false;
    if (!isInt(s.wasteFan, 0, 3) || !isInt(s.score, 0, 1e9) || !isInt(s.moves, 0, 1e9)) return false;

    const seen = new Array(52).fill(false);
    let count = 0;
    const take = (id) => {
      if (!isInt(id, 0, 51) || seen[id]) return false;
      seen[id] = true;
      count++;
      return true;
    };

    for (const id of s.stock) if (!take(id)) return false;
    for (const id of s.waste) if (!take(id)) return false;
    for (const f of s.foundations) {
      if (!Array.isArray(f) || f.length > 13) return false;
      for (let i = 0; i < f.length; i++) {
        if (!take(f[i])) return false;
        if (rankOf(f[i]) !== i + 1) return false;
        if (i > 0 && suitOf(f[i]) !== suitOf(f[0])) return false;
      }
    }
    for (const col of s.tableau) {
      if (!col || typeof col !== 'object' || !Array.isArray(col.cards)) return false;
      const n = col.cards.length;
      if (!isInt(col.down, 0, 51)) return false;
      if (n === 0 ? col.down !== 0 : col.down >= n) return false;
      for (let i = 0; i < n; i++) {
        if (!take(col.cards[i])) return false;
        if (i > col.down && !fitsOnTableauCard(col.cards[i], col.cards[i - 1])) return false;
      }
    }
    return count === 52;
  }

  function cloneSnapshot(s) {
    return {
      stock: s.stock.slice(),
      waste: s.waste.slice(),
      foundations: s.foundations.map((f) => f.slice()),
      tableau: s.tableau.map((c) => ({ down: c.down, cards: c.cards.slice() })),
      wasteFan: Math.min(s.wasteFan, s.waste.length),
      score: s.score,
      moves: s.moves,
    };
  }

  class Game {
    constructor(state) {
      this.seed = state.seed >>> 0;
      this.drawCount = state.drawCount;
      this.history = [];
      this.applySnapshot(state);
      if (Array.isArray(state.history)) this.history = state.history.map(cloneSnapshot);
    }

    static deal(seed, drawCount) {
      const deck = shuffledDeck(seed >>> 0);
      const tableau = [];
      for (let c = 0; c < 7; c++) tableau.push({ down: c, cards: [] });
      let k = 0;
      for (let row = 0; row < 7; row++) {
        for (let c = row; c < 7; c++) tableau[c].cards.push(deck[k++]);
      }
      return new Game({
        seed,
        drawCount: drawCount === 3 ? 3 : 1,
        stock: deck.slice(k).reverse(),
        waste: [],
        foundations: [[], [], [], []],
        tableau,
        wasteFan: 0,
        score: 0,
        moves: 0,
      });
    }

    static fromJSON(obj) {
      if (!obj || typeof obj !== 'object') return null;
      if (!isInt(obj.seed, 0, 4294967295)) return null;
      if (obj.drawCount !== 1 && obj.drawCount !== 3) return null;
      if (!validSnapshot(obj)) return null;
      let history = Array.isArray(obj.history) ? obj.history : [];
      if (!history.every(validSnapshot)) history = [];
      return new Game(Object.assign({}, obj, { history }));
    }

    toJSON() {
      return Object.assign(this.snapshot(), {
        seed: this.seed,
        drawCount: this.drawCount,
        history: this.history.map(cloneSnapshot),
      });
    }

    snapshot() {
      return cloneSnapshot(this);
    }

    applySnapshot(s) {
      const c = cloneSnapshot(s);
      this.stock = c.stock;
      this.waste = c.waste;
      this.foundations = c.foundations;
      this.tableau = c.tableau;
      this.wasteFan = c.wasteFan;
      this.score = c.score;
      this.moves = c.moves;
    }

    pushHistory() {
      this.history.push(this.snapshot());
      if (this.history.length > MAX_HISTORY) this.history.shift();
    }

    pile(ref) {
      if (ref === 'stock') return this.stock;
      if (ref === 'waste') return this.waste;
      if (isFoundationRef(ref)) return this.foundations[refIndex(ref)];
      if (isTableauRef(ref)) return this.tableau[refIndex(ref)].cards;
      return null;
    }

    // ---- Queries -----------------------------------------------------------

    isWon() {
      return this.foundations.every((f) => f.length === 13);
    }

    canUndo() {
      return this.history.length > 0 && !this.isWon();
    }

    canDraw() {
      return this.stock.length > 0 || this.waste.length > 0;
    }

    canPlaceOnFoundation(id, fi) {
      const f = this.foundations[fi];
      if (f.length === 0) return rankOf(id) === 1;
      const top = f[f.length - 1];
      return suitOf(top) === suitOf(id) && rankOf(id) === rankOf(top) + 1;
    }

    canPlaceOnTableau(id, ti) {
      const cards = this.tableau[ti].cards;
      if (cards.length === 0) return rankOf(id) === 13;
      return fitsOnTableauCard(id, cards[cards.length - 1]);
    }

    foundationFor(id) {
      for (let f = 0; f < 4; f++) if (this.canPlaceOnFoundation(id, f)) return f;
      return -1;
    }

    // The cards that would move if the player picks up card `index` of `from`,
    // or null when that card cannot be picked up.
    getRun(from, index) {
      if (!Number.isInteger(index)) return null;
      if (from === 'waste' || isFoundationRef(from)) {
        const p = this.pile(from);
        return p.length > 0 && index === p.length - 1 ? [p[index]] : null;
      }
      if (isTableauRef(from)) {
        const col = this.tableau[refIndex(from)];
        if (index < col.down || index >= col.cards.length) return null;
        const run = col.cards.slice(index);
        for (let i = 1; i < run.length; i++) {
          if (!fitsOnTableauCard(run[i], run[i - 1])) return null;
        }
        return run;
      }
      return null;
    }

    canMove(from, index, to) {
      if (from === to) return false;
      const run = this.getRun(from, index);
      if (!run) return false;
      if (isFoundationRef(to)) {
        return run.length === 1 && !isFoundationRef(from) && this.canPlaceOnFoundation(run[0], refIndex(to));
      }
      if (isTableauRef(to)) return this.canPlaceOnTableau(run[0], refIndex(to));
      return false;
    }

    // Best destination when the player taps a card: foundation first (single
    // cards only), then a column that already has cards, then an empty column.
    findSmartMove(from, index) {
      const run = this.getRun(from, index);
      if (!run) return null;
      if (run.length === 1 && !isFoundationRef(from)) {
        const f = this.foundationFor(run[0]);
        if (f !== -1) return FOUNDATION_REFS[f];
      }
      let empty = null;
      for (let t = 0; t < 7; t++) {
        const to = TABLEAU_REFS[t];
        if (to === from || !this.canPlaceOnTableau(run[0], t)) continue;
        if (this.tableau[t].cards.length > 0) return to;
        if (empty === null) empty = to;
      }
      // A king that already heads its own column gains nothing from moving to another empty one.
      if (empty !== null && !(isTableauRef(from) && index === 0)) return empty;
      return null;
    }

    // A suggested move: {type:'move', from, index, to}, {type:'draw'},
    // {type:'recycle'}, or null when nothing useful is left.
    getHint() {
      // 1. Tableau top card to a foundation.
      for (let t = 0; t < 7; t++) {
        const cards = this.tableau[t].cards;
        if (!cards.length) continue;
        const f = this.foundationFor(cards[cards.length - 1]);
        if (f !== -1) return { type: 'move', from: TABLEAU_REFS[t], index: cards.length - 1, to: FOUNDATION_REFS[f] };
      }
      // 2. Waste card to a foundation.
      if (this.waste.length) {
        const f = this.foundationFor(this.waste[this.waste.length - 1]);
        if (f !== -1) return { type: 'move', from: 'waste', index: this.waste.length - 1, to: FOUNDATION_REFS[f] };
      }
      // 3. Move a whole face-up run to uncover a card or empty a column.
      for (let t = 0; t < 7; t++) {
        const col = this.tableau[t];
        if (!col.cards.length) continue;
        const i = col.down;
        if (i === 0 && rankOf(col.cards[0]) === 13) continue;
        for (let d = 0; d < 7; d++) {
          if (d === t || !this.canPlaceOnTableau(col.cards[i], d)) continue;
          return { type: 'move', from: TABLEAU_REFS[t], index: i, to: TABLEAU_REFS[d] };
        }
      }
      // 4. Move part of a run so the card beneath can go to a foundation.
      for (let t = 0; t < 7; t++) {
        const col = this.tableau[t];
        for (let i = col.down + 1; i < col.cards.length; i++) {
          if (this.foundationFor(col.cards[i - 1]) === -1) continue;
          for (let d = 0; d < 7; d++) {
            if (d !== t && this.canPlaceOnTableau(col.cards[i], d)) {
              return { type: 'move', from: TABLEAU_REFS[t], index: i, to: TABLEAU_REFS[d] };
            }
          }
        }
      }
      // 5. Waste card to the tableau.
      if (this.waste.length) {
        const id = this.waste[this.waste.length - 1];
        for (let d = 0; d < 7; d++) {
          if (this.canPlaceOnTableau(id, d)) return { type: 'move', from: 'waste', index: this.waste.length - 1, to: TABLEAU_REFS[d] };
        }
      }
      // 6. Go through the stock, but only if some card there could be played.
      const reserve = this.stock.concat(this.waste);
      const playable = reserve.some((id) => {
        if (this.foundationFor(id) !== -1) return true;
        for (let d = 0; d < 7; d++) if (this.canPlaceOnTableau(id, d)) return true;
        return false;
      });
      if (playable) return { type: this.stock.length ? 'draw' : 'recycle' };
      return null;
    }

    canAutoFinish() {
      return (
        !this.isWon() &&
        this.stock.length === 0 &&
        this.waste.length === 0 &&
        this.tableau.every((c) => c.down === 0)
      );
    }

    // Lowest tableau card that can go to a foundation (used by auto-finish).
    nextAutoFinishMove() {
      let best = null;
      for (let t = 0; t < 7; t++) {
        const cards = this.tableau[t].cards;
        if (!cards.length) continue;
        const id = cards[cards.length - 1];
        const f = this.foundationFor(id);
        if (f === -1) continue;
        if (!best || rankOf(id) < rankOf(best.id)) {
          best = { from: TABLEAU_REFS[t], index: cards.length - 1, to: FOUNDATION_REFS[f], id };
        }
      }
      return best;
    }

    // ---- Actions (each returns a result object, or null if nothing happened) --

    draw() {
      if (this.stock.length > 0) {
        this.pushHistory();
        const n = Math.min(this.drawCount, this.stock.length);
        const cards = [];
        for (let i = 0; i < n; i++) {
          const id = this.stock.pop();
          this.waste.push(id);
          cards.push(id);
        }
        this.wasteFan = n;
        this.moves += 1;
        return { type: 'draw', cards };
      }
      if (this.waste.length > 0) {
        this.pushHistory();
        // Turning the waste pile over: its bottom card becomes the stock's top.
        this.stock = this.waste.slice().reverse();
        this.waste = [];
        this.wasteFan = 0;
        const penalty = this.drawCount === 1 ? SCORE.RECYCLE_DRAW1 : SCORE.RECYCLE_DRAW3;
        this.score = Math.max(0, this.score + penalty);
        this.moves += 1;
        return { type: 'recycle', cards: this.stock.slice() };
      }
      return null;
    }

    move(from, index, to) {
      if (!this.canMove(from, index, to)) return null;
      this.pushHistory();
      const cards = this.pile(from).splice(index);
      const dst = this.pile(to);
      for (const id of cards) dst.push(id);

      let delta = 0;
      if (from === 'waste') {
        delta += isFoundationRef(to) ? SCORE.TO_FOUNDATION : SCORE.WASTE_TO_TABLEAU;
        this.wasteFan = this.waste.length === 0 ? 0 : Math.max(1, this.wasteFan - 1);
      } else if (isTableauRef(from) && isFoundationRef(to)) {
        delta += SCORE.TO_FOUNDATION;
      } else if (isFoundationRef(from) && isTableauRef(to)) {
        delta += SCORE.FOUNDATION_TO_TABLEAU;
      }

      let flipped = null;
      if (isTableauRef(from)) {
        const col = this.tableau[refIndex(from)];
        if (col.cards.length > 0 && col.down >= col.cards.length) {
          col.down = col.cards.length - 1;
          flipped = col.cards[col.down];
          delta += SCORE.REVEAL;
        }
      }

      this.score = Math.max(0, this.score + delta);
      this.moves += 1;
      return { type: 'move', from, to, cards, flipped };
    }

    undo() {
      if (!this.canUndo()) return false;
      this.applySnapshot(this.history.pop());
      return true;
    }
  }

  const api = {
    Game,
    SCORE,
    SUIT_NAMES,
    RANK_LABELS,
    RANK_NAMES,
    FOUNDATION_REFS,
    TABLEAU_REFS,
    suitOf,
    rankOf,
    isRed,
    cardName,
    isFoundationRef,
    isTableauRef,
    refIndex,
    validSnapshot,
    shuffledDeck,
  };

  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.Solitaire = api;
})(typeof window !== 'undefined' ? window : globalThis);
