/*
 * Winnable-deal search for Klondike. No DOM access; runs in the browser
 * (window.SolitaireSolver) and in Node (module.exports).
 *
 * A depth-first search with full knowledge of every card looks for a winning
 * line. It is deliberately allowed to miss some winning lines (it prunes
 * moves that are rarely useful, caps solution length and work), but it can
 * never accept a deal that cannot be won: `replay` plays the solution it
 * found through the real rules in engine.js, and a deal only counts as
 * winnable if that replay ends with all 52 cards on the foundations.
 *
 * The search is resumable: call `step(n)` repeatedly to spread the work
 * across animation frames instead of freezing the page.
 */
(function (root) {
  'use strict';

  const S = typeof module !== 'undefined' && module.exports ? require('./engine.js') : root.Solitaire;
  const { Game } = S;

  const SUIT = [];
  const RANK = [];
  const RED = [];
  for (let id = 0; id < 52; id++) {
    SUIT[id] = S.suitOf(id);
    RANK[id] = S.rankOf(id);
    RED[id] = S.isRed(id) ? 1 : 0;
  }
  // The two suits of the opposite colour (suits: 0 spades, 1 hearts, 2 diamonds, 3 clubs).
  const OPPOSITE = [[1, 2], [0, 3], [0, 3], [1, 2]];

  const DEFAULTS = {
    maxMoves: 100, // longest solution accepted, counted in card moves (not stock clicks)
    maxNodes: 150000, // positions explored before giving up on a deal
  };

  const fits = (card, below) => RED[card] !== RED[below] && RANK[card] === RANK[below] - 1;
  const chars = (arr) => {
    let s = '';
    for (let i = 0; i < arr.length; i++) s += String.fromCharCode(48 + arr[i]);
    return s;
  };

  class Search {
    constructor(game, options) {
      const opts = Object.assign({}, DEFAULTS, options);
      this.maxMoves = opts.maxMoves;
      this.maxNodes = opts.maxNodes;
      this.drawCount = game.drawCount;

      this.cols = game.tableau.map((c) => c.cards.slice());
      this.down = game.tableau.map((c) => c.down);
      this.found = [0, 0, 0, 0]; // cards on the foundation of each suit
      for (const f of game.foundations) if (f.length) this.found[SUIT[f[0]]] = f.length;
      this.foundTotal = this.found[0] + this.found[1] + this.found[2] + this.found[3];
      // Stock and waste as one list in the order cards are turned over.
      // Cards before index p are on the waste (T[p - 1] on top); the rest are in the stock.
      this.T = game.waste.concat(game.stock.slice().reverse());
      this.p = game.waste.length;

      this.nodes = 0;
      this.depth = 0;
      this.seen = new Map(); // position key -> shallowest depth explored
      this.stack = [];
      this.status = 'running';
      this.reason = '';
      this.solution = null;
      this.solutionMoves = 0;

      this.rootUndo = [];
      this.autoplay(this.rootUndo);
      this.depth = this.rootUndo.length;
      if (this.isDone()) {
        this.finish([]);
      } else {
        this.seen.set(this.key(), this.depth);
        this.stack.push({ moves: this.generate(), i: 0, undo: null });
      }
    }

    // ---- Position helpers ----

    canFound(card) {
      return this.found[SUIT[card]] === RANK[card] - 1;
    }

    // A foundation move that can never hurt: nothing could ever need to sit on this card.
    isSafeFoundation(card) {
      if (!this.canFound(card)) return false;
      const r = RANK[card];
      if (r <= 2) return true;
      const [a, b] = OPPOSITE[SUIT[card]];
      return this.found[a] >= r - 1 && this.found[b] >= r - 1;
    }

    // Once the stock is gone and every card is face up, the game always finishes.
    isDone() {
      if (this.T.length) return false;
      for (let c = 0; c < 7; c++) if (this.down[c]) return false;
      return true;
    }

    // Stock/waste positions whose card can be brought to the top of the waste.
    accessible() {
      const len = this.T.length;
      const out = [];
      if (!len) return out;
      if (this.drawCount === 1) {
        // Drawing one at a time (with free recycling) reaches every card.
        const start = this.p > 0 ? this.p - 1 : 0;
        for (let k = 0; k < len; k++) out.push((start + k) % len);
        return out;
      }
      const seen = new Uint8Array(len);
      const add = (q) => {
        if (q >= 0 && !seen[q]) {
          seen[q] = 1;
          out.push(q);
        }
      };
      if (this.p > 0) add(this.p - 1);
      let x = this.p;
      while (x < len) {
        x = Math.min(x + this.drawCount, len);
        add(x - 1);
      }
      x = 0; // after turning the waste back over
      while (x < len) {
        x = Math.min(x + this.drawCount, len);
        add(x - 1);
      }
      return out;
    }

    key() {
      const parts = [];
      for (let c = 0; c < 7; c++) parts.push(String.fromCharCode(48 + this.down[c]) + chars(this.cols[c]));
      parts.sort(); // columns are interchangeable
      let k = chars(this.found) + parts.join(',') + '|' + chars(this.T);
      // With one-card draws every stock card is always reachable, so the
      // stock position doesn't matter; with three-card draws it does.
      if (this.drawCount !== 1) k += '|' + this.p;
      return k;
    }

    // ---- Making and unmaking moves ----

    flipIfNeeded(c) {
      const col = this.cols[c];
      if (col.length && this.down[c] >= col.length) {
        this.down[c] = col.length - 1;
        return true;
      }
      return false;
    }

    // Applies one move, appending an undo record to `undo`.
    apply(m, undo) {
      if (m.t === 'tf') {
        const card = this.cols[m.c].pop();
        this.found[SUIT[card]]++;
        this.foundTotal++;
        undo.push({ t: 'tf', c: m.c, card, flipped: this.flipIfNeeded(m.c) });
      } else if (m.t === 'wf' || m.t === 'wt') {
        const card = this.T[m.q];
        this.T.splice(m.q, 1);
        const oldP = this.p;
        this.p = m.q;
        if (m.t === 'wf') {
          this.found[SUIT[card]]++;
          this.foundTotal++;
        } else {
          this.cols[m.d].push(card);
        }
        undo.push({ t: m.t, q: m.q, d: m.d, card, oldP });
      } else {
        const run = this.cols[m.c].splice(m.i);
        for (const card of run) this.cols[m.d].push(card);
        undo.push({ t: 'tt', c: m.c, i: m.i, d: m.d, n: run.length, flipped: this.flipIfNeeded(m.c) });
      }
    }

    unapply(u) {
      if (u.t === 'tf') {
        if (u.flipped) this.down[u.c]++;
        this.cols[u.c].push(u.card);
        this.found[SUIT[u.card]]--;
        this.foundTotal--;
      } else if (u.t === 'wf' || u.t === 'wt') {
        if (u.t === 'wf') {
          this.found[SUIT[u.card]]--;
          this.foundTotal--;
        } else {
          this.cols[u.d].pop();
        }
        this.T.splice(u.q, 0, u.card);
        this.p = u.oldP;
      } else {
        if (u.flipped) this.down[u.c]++;
        const run = this.cols[u.d].splice(this.cols[u.d].length - u.n);
        for (const card of run) this.cols[u.c].push(card);
      }
    }

    revert(undo) {
      for (let j = undo.length - 1; j >= 0; j--) this.unapply(undo[j]);
      this.depth -= undo.length;
    }

    // Plays every safe foundation move from the columns and the waste top.
    autoplay(undo) {
      let again = true;
      while (again) {
        again = false;
        for (let c = 0; c < 7; c++) {
          const col = this.cols[c];
          if (col.length && this.isSafeFoundation(col[col.length - 1])) {
            this.apply({ t: 'tf', c }, undo);
            again = true;
          }
        }
        if (this.p > 0 && this.isSafeFoundation(this.T[this.p - 1])) {
          this.apply({ t: 'wf', q: this.p - 1 }, undo);
          again = true;
        }
      }
    }

    // Candidate moves, most promising first. Foundation-to-column moves are
    // left out on purpose: they are almost never needed to win.
    generate() {
      const toFoundation = [];
      const reveal = [];
      const fromStock = [];
      const other = [];
      const Q = this.accessible();
      let firstEmpty = -1;
      for (let d = 0; d < 7; d++) {
        if (!this.cols[d].length) {
          firstEmpty = d;
          break;
        }
      }

      for (let c = 0; c < 7; c++) {
        const col = this.cols[c];
        if (col.length && this.canFound(col[col.length - 1])) toFoundation.push({ t: 'tf', c });
      }
      for (const q of Q) if (this.canFound(this.T[q])) toFoundation.push({ t: 'wf', q });

      for (let c = 0; c < 7; c++) {
        const col = this.cols[c];
        for (let i = this.down[c]; i < col.length; i++) {
          const card = col[i];
          // Splitting a run only helps if it frees the card above for a foundation.
          if (i > this.down[c] && !this.canFound(col[i - 1])) continue;
          // A King already heading its column gains nothing from moving.
          if (i === 0 && RANK[card] === 13) continue;
          for (let d = 0; d < 7; d++) {
            if (d === c) continue;
            const dst = this.cols[d];
            if (dst.length === 0) {
              if (RANK[card] !== 13 || d !== firstEmpty) continue;
            } else if (!fits(card, dst[dst.length - 1])) continue;
            const m = { t: 'tt', c, i, d, prio: this.down[c] };
            if (i === this.down[c] && this.down[c] > 0) reveal.push(m);
            else other.push(m);
          }
        }
      }
      reveal.sort((a, b) => b.prio - a.prio);

      for (const q of Q) {
        const card = this.T[q];
        for (let d = 0; d < 7; d++) {
          const dst = this.cols[d];
          if (dst.length === 0) {
            if (RANK[card] === 13 && d === firstEmpty) fromStock.push({ t: 'wt', q, d });
          } else if (fits(card, dst[dst.length - 1])) {
            fromStock.push({ t: 'wt', q, d });
          }
        }
      }
      return toFoundation.concat(reveal, fromStock, other);
    }

    // ---- Search ----

    // Explores up to `budget` more positions. Returns 'running', 'solved' or 'failed'.
    step(budget) {
      if (this.status !== 'running') return this.status;
      const end = Math.min(this.nodes + (budget || this.maxNodes), this.maxNodes);
      while (this.nodes < end) {
        const frame = this.stack[this.stack.length - 1];
        if (!frame) {
          this.status = 'failed';
          this.reason = 'exhausted';
          return this.status;
        }
        if (frame.i >= frame.moves.length) {
          this.stack.pop();
          if (frame.undo) this.revert(frame.undo);
          continue;
        }
        const undo = [];
        this.apply(frame.moves[frame.i++], undo);
        this.autoplay(undo);
        this.depth += undo.length;
        this.nodes++;

        // Every card not yet on a foundation needs at least one more move.
        if (this.depth + (52 - this.foundTotal) > this.maxMoves) {
          this.revert(undo);
          continue;
        }
        if (this.isDone()) {
          this.finish(undo);
          return this.status;
        }
        const k = this.key();
        const prev = this.seen.get(k);
        if (prev !== undefined && prev <= this.depth) {
          this.revert(undo);
          continue;
        }
        this.seen.set(k, this.depth);
        this.stack.push({ moves: this.generate(), i: 0, undo });
      }
      if (this.nodes >= this.maxNodes) {
        this.status = 'failed';
        this.reason = 'budget';
      }
      return this.status;
    }

    finish(lastUndo) {
      const records = this.rootUndo.slice();
      for (const f of this.stack) if (f.undo) records.push(...f.undo);
      records.push(...lastUndo);
      const steps = records.map((u) => {
        if (u.t === 'tf') return ['tf', u.c];
        if (u.t === 'wf') return ['wf', u.card];
        if (u.t === 'wt') return ['wt', u.card, u.d];
        return ['tt', u.c, u.i, u.d];
      });
      steps.push(['finish']);
      this.solution = steps;
      this.solutionMoves = records.length + (52 - this.foundTotal);
      this.status = 'solved';
      this.seen = null; // free memory
      this.stack = [];
    }
  }

  // Plays a solution through the real rules, one player action at a time
  // (every stock click is its own action). Each action is passed to
  // `record`. Returns the finished Game if it ends in a win, otherwise null.
  function play(seed, drawCount, solution, record) {
    if (!Array.isArray(solution)) return null;
    const g = Game.deal(seed, drawCount);
    const draw = () => {
      if (!g.draw()) return false;
      record({ type: 'draw' });
      return true;
    };
    const move = (from, index, to) => {
      if (!g.move(from, index, to)) return false;
      record({ type: 'move', from, index, to });
      return true;
    };
    // Turns over stock cards until `card` is on top of the waste.
    const bringToWaste = (card) => {
      for (let guard = 0; guard < 120; guard++) {
        if (g.waste.length && g.waste[g.waste.length - 1] === card) return true;
        if (!draw()) return false;
      }
      return false;
    };
    for (const st of solution) {
      const kind = Array.isArray(st) ? st[0] : null;
      if (kind === 'tf') {
        const col = g.tableau[st[1]] && g.tableau[st[1]].cards;
        if (!col || !col.length) return null;
        const f = g.foundationFor(col[col.length - 1]);
        if (f < 0 || !move('t' + st[1], col.length - 1, 'f' + f)) return null;
      } else if (kind === 'wf' || kind === 'wt') {
        if (!bringToWaste(st[1])) return null;
        let to;
        if (kind === 'wf') {
          const f = g.foundationFor(st[1]);
          if (f < 0) return null;
          to = 'f' + f;
        } else {
          to = 't' + st[2];
        }
        if (!move('waste', g.waste.length - 1, to)) return null;
      } else if (kind === 'tt') {
        if (!move('t' + st[1], st[2], 't' + st[3])) return null;
      } else if (kind === 'finish') {
        if (g.isWon()) continue; // the safe foundation moves already finished it
        if (!g.canAutoFinish()) return null;
        let m;
        while ((m = g.nextAutoFinishMove())) {
          if (!move(m.from, m.index, m.to)) return null;
        }
      } else {
        return null;
      }
    }
    return g.isWon() ? g : null;
  }

  // The finished Game if the solution wins this deal, otherwise null.
  function replay(seed, drawCount, solution) {
    return play(seed, drawCount, solution, () => {});
  }

  // The solution as the list of actions a player would take, for
  // step-by-step playback: { type: 'draw' } or { type: 'move', from, index, to }.
  // Null if the solution doesn't win this deal.
  function solutionActions(seed, drawCount, solution) {
    const actions = [];
    return play(seed, drawCount, solution, (a) => actions.push(a)) ? actions : null;
  }

  // Searches a deal from its start and returns its winning actions, or null.
  function findSolutionActions(seed, drawCount, options) {
    const search = new Search(Game.deal(seed, drawCount), options);
    search.step();
    return search.status === 'solved' ? solutionActions(seed, drawCount, search.solution) : null;
  }

  // Convenience for Node and tests: searches one deal to completion.
  function checkDeal(seed, drawCount, options) {
    const search = new Search(Game.deal(seed, drawCount), options);
    search.step();
    const won = search.status === 'solved' ? replay(seed, drawCount, search.solution) : null;
    return {
      winnable: !!won,
      status: search.status,
      reason: search.reason,
      nodes: search.nodes,
      cardMoves: won ? search.solutionMoves : 0,
      gameMoves: won ? won.moves : 0,
      solution: won ? search.solution : null,
    };
  }

  const api = { Search, replay, solutionActions, findSolutionActions, checkDeal, DEFAULTS };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.SolitaireSolver = api;
})(typeof window !== 'undefined' ? window : globalThis);
