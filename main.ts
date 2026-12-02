// Nonogram solver: exact DP line solving + constraint propagation + DFS search.
//
// Strategy:
//  1. Line solver: for one row/column, dynamic programming over block placements
//     computes, for every cell, whether it can be filled and whether it can be
//     empty in some completion consistent with the clue and the known cells.
//     Cells forced one way in every completion are deduced.
//  2. Propagation: queue-based; solving a line that changes a cell re-queues the
//     crossing line, until a fixed point, a contradiction, or a full solution.
//  3. Full probing: try both values of every unknown cell and propagate;
//     a value that contradicts is ruled out, which often collapses the
//     puzzle to a handful of unknowns (the random planted puzzles resist
//     plain line solving almost completely). Probing rounds stop early when
//     they force almost nothing.
//  4. Search: when propagation and probing stall with few cells left, branch
//     on a whole line — the line with the fewest consistent placements —
//     trying each placement in turn (a placement fixes many cells at once,
//     unlike a single-cell branch). If a line has too many placements,
//     fall back to branching on one of its unknown cells.
//     The search budget is a deterministic node count (never the wall clock),
//     scaled per puzzle by its size, so two runs are byte-identical.
//  5. If the budget runs out, the best partial grid is emitted with unknowns
//     left empty so the answer is always in the required format.
//
// Input:  /input/<id>/puzzle.txt  ("<W> <H>", H row clues, W column clues; "0" = empty)
// Output: /output/<id>/solution.txt ("#" filled, "." empty, one line per row)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;
const PLACEMENT_LIMIT = 24;
const BRANCH_CAP = 12; // branch over a line's placements only when few enough

// ---------------------------------------------------------------- line solver
// clue: number[] of block lengths (empty array = no blocks).
// cells: Int8Array length n, values -1/0/1. out: Int8Array length n, receives
// the deduced values (cells already known keep their value; newly forced
// cells get 0/1; the rest stay -1). Returns false when no completion exists.
// scr: reusable scratch buffers (pref, suff, badFill, badEmpty, fillable).
function solveLine(clue, cells, out, scr) {
  const n = cells.length;
  const m = clue.length;
  const W = n + 1;
  const pref = scr.pref;
  const suff = scr.suff;
  const badFill = scr.badFill;
  const badEmpty = scr.badEmpty;
  for (let i = 0; i < n; i++) {
    badFill[i + 1] = badFill[i] + (cells[i] === 0 ? 1 : 0);
    badEmpty[i + 1] = badEmpty[i] + (cells[i] === 1 ? 1 : 0);
  }
  const allFill = (l, r) => badFill[r] - badFill[l] === 0;
  const allEmpty = (l, r) => badEmpty[r] - badEmpty[l] === 0;
  const canEmpty = (i) => cells[i] !== 1;

  // pref[j][p]: first j blocks fit inside cells [0..p).
  for (let p = 0; p <= n; p++) pref[p] = allEmpty(0, p) ? 1 : 0;
  for (let j = 1; j <= m; j++) {
    const bl = clue[j - 1];
    for (let p = 0; p <= n; p++) {
      let v = 0;
      if (p > 0 && canEmpty(p - 1) && pref[j * W + p - 1]) v = 1;
      if (!v && p >= bl) {
        const s = p - bl;
        if (allFill(s, p) && (s === 0 || canEmpty(s - 1)) && pref[(j - 1) * W + (s === 0 ? 0 : s - 1)]) v = 1;
      }
      pref[j * W + p] = v;
    }
  }
  if (!pref[m * W + n]) return false;
  // suff[j][p]: blocks j..m-1 fit inside cells [p..n).
  for (let p = 0; p <= n; p++) suff[m * W + p] = allEmpty(p, n) ? 1 : 0;
  for (let j = m - 1; j >= 0; j--) {
    const bl = clue[j];
    for (let p = n; p >= 0; p--) {
      let v = 0;
      if (p < n && canEmpty(p) && suff[j * W + p + 1]) v = 1;
      if (!v) {
        const e = p + bl;
        if (e <= n && allFill(p, e) && (e === n || canEmpty(e)) && suff[(j + 1) * W + (e === n ? n : e + 1)]) v = 1;
      }
      suff[j * W + p] = v;
    }
  }
  // Cells some block can cover: enumerate every placeable start of every block.
  const fillable = scr.fillable;
  fillable.fill(0, 0, n);
  for (let j = 0; j < m; j++) {
    const bl = clue[j];
    for (let s = 0; s + bl <= n; s++) {
      const e = s + bl;
      if (!allFill(s, e)) continue;
      if (s > 0 && !canEmpty(s - 1)) continue;
      if (e < n && !canEmpty(e)) continue;
      if (!pref[j * W + (s === 0 ? 0 : s - 1)]) continue;
      if (!suff[(j + 1) * W + (e === n ? n : e + 1)]) continue;
      for (let i = s; i < e; i++) fillable[i] = 1;
    }
  }
  for (let i = 0; i < n; i++) {
    let be = 0;
    if (canEmpty(i)) {
      for (let j = 0; j <= m; j++) {
        if (pref[j * W + i] && suff[j * W + i + 1]) { be = 1; break; }
      }
    }
    const bf = fillable[i] === 1;
    if (!be && !bf) return false;
    out[i] = be ? (bf ? UNKNOWN : EMPTY) : FILLED;
  }
  return true;
}

// Enumerate consistent placements of a line (each a full Int8Array of 0/1),
// stopping after `limit` placements. Returns the placements found.
function enumPlacements(clue, cells, limit) {
  const n = cells.length;
  const m = clue.length;
  const out = [];
  const cur = new Int8Array(n);
  function rec(j, pos) {
    if (out.length >= limit) return;
    if (j === m) {
      for (let i = pos; i < n; i++) cur[i] = 0;
      for (let i = 0; i < n; i++) if (cells[i] !== -1 && cells[i] !== cur[i]) return;
      out.push(cur.slice());
      return;
    }
    const bl = clue[j];
    for (let s = pos; s + bl <= n; s++) {
      let ok = true;
      for (let i = pos; i < s; i++) {
        if (cells[i] === 1) { ok = false; break; }
        cur[i] = 0;
      }
      if (!ok) break; // a filled cell in the empty run blocks every later start too
      for (let i = s; i < s + bl; i++) {
        if (cells[i] === 0) { ok = false; break; }
        cur[i] = 1;
      }
      if (!ok) continue;
      if (s + bl < n && cells[s + bl] === 1) continue; // separator must be empty
      if (s + bl < n) cur[s + bl] = 0;
      rec(j + 1, s + bl + 1);
      if (out.length >= limit) return;
    }
  }
  rec(0, 0);
  return out;
}

// ------------------------------------------------------------------- puzzle
class Puzzle {
  constructor(width, height, rowClues, colClues) {
    this.W = width;
    this.H = height;
    this.rowClues = rowClues;
    this.colClues = colClues;
    this.grid = new Int8Array(width * height).fill(UNKNOWN);
    this.nodes = 0;
    this.budgetHit = false;
    const maxN = Math.max(width, height);
    let maxM = 0;
    for (const c of [...rowClues, ...colClues]) if (c.length > maxM) maxM = c.length;
    this.scr = {
      pref: new Uint8Array((maxM + 1) * (maxN + 1)),
      suff: new Uint8Array((maxM + 1) * (maxN + 1)),
      badFill: new Int32Array(maxN + 1),
      badEmpty: new Int32Array(maxN + 1),
      fillable: new Uint8Array(maxN),
    };
    this.line = new Int8Array(maxN);
    this.lineOut = new Int8Array(maxN);
  }

  // Extract a line's current cells into this.line; returns its clue and length.
  readLine(grid, lineIdx) {
    const { W, H } = this;
    if (lineIdx < H) {
      for (let c = 0; c < W; c++) this.line[c] = grid[lineIdx * W + c];
      return { clue: this.rowClues[lineIdx], n: W };
    }
    const c = lineIdx - H;
    for (let r = 0; r < H; r++) this.line[r] = grid[r * W + c];
    return { clue: this.colClues[c], n: H };
  }

  // Solve one line of the grid in place. Returns false on contradiction.
  solveOne(grid, lineIdx, queue, inQueue) {
    const { W, H } = this;
    const { clue, n } = this.readLine(grid, lineIdx);
    const cells = this.line.subarray(0, n);
    const out = this.lineOut.subarray(0, n);
    if (!solveLine(clue, cells, out, this.scr)) return false;
    if (lineIdx < H) {
      for (let c = 0; c < W; c++) {
        const v = out[c];
        const idx = lineIdx * W + c;
        if (v !== UNKNOWN && grid[idx] === UNKNOWN) {
          grid[idx] = v;
          const q = H + c;
          if (!inQueue[q]) { inQueue[q] = 1; queue.push(q); }
        }
      }
    } else {
      const c = lineIdx - H;
      for (let r = 0; r < H; r++) {
        const v = out[r];
        const idx = r * W + c;
        if (v !== UNKNOWN && grid[idx] === UNKNOWN) {
          grid[idx] = v;
          if (!inQueue[r]) { inQueue[r] = 1; queue.push(r); }
        }
      }
    }
    return true;
  }

  // Propagate to a fixed point, starting from the given dirty lines only
  // (a child node only re-solves the lines its branched cells touch; the
  // cascade re-queues the rest). seedLines null = all lines (root call).
  // Returns 'solved' | 'stuck' | 'contradiction'.
  propagate(grid, seedLines) {
    const { W, H } = this;
    const total = H + W;
    const queue = [];
    const inQueue = new Uint8Array(total);
    const seeds = seedLines ?? Array.from({ length: total }, (_, i) => i);
    for (const i of seeds) { queue.push(i); inQueue[i] = 1; }
    let head = 0;
    while (head < queue.length) {
      const li = queue[head++];
      inQueue[li] = 0;
      if (!this.solveOne(grid, li, queue, inQueue)) return 'contradiction';
    }
    for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return 'solved';
  }

  // Line (row or column index) with the fewest unknown cells (>0), plus its
  // first unknown cell. Returns null when the grid is full.
  pickLine(grid) {
    const { W, H } = this;
    let best = -1;
    let bestCount = Infinity;
    let bestFirst = -1;
    for (let r = 0; r < H; r++) {
      let cnt = 0;
      let first = -1;
      for (let c = 0; c < W; c++) {
        if (grid[r * W + c] === UNKNOWN) { cnt++; if (first < 0) first = r * W + c; }
      }
      if (cnt > 0 && cnt < bestCount) { bestCount = cnt; best = r; bestFirst = first; if (cnt === 1) return { line: best, first: bestFirst, count: bestCount }; }
    }
    for (let c = 0; c < W; c++) {
      let cnt = 0;
      let first = -1;
      for (let r = 0; r < H; r++) {
        if (grid[r * W + c] === UNKNOWN) { cnt++; if (first < 0) first = r * W + c; }
      }
      if (cnt > 0 && cnt < bestCount) { bestCount = cnt; best = H + c; bestFirst = first; if (cnt === 1) return { line: best, first: bestFirst, count: bestCount }; }
    }
    if (best < 0) return null;
    return { line: best, first: bestFirst, count: bestCount };
  }

  // The line with the fewest consistent placements (at least 2, at most
  // BRANCH_CAP, counted exactly). Returns null when every line has more
  // than BRANCH_CAP placements (or is already full).
  pickBranchLine(grid) {
    const { W, H } = this;
    let bestLine = -1;
    let bestPl = null;
    let bestCount = Infinity;
    for (let li = 0; li < H + W; li++) {
      const { clue, n } = this.readLine(grid, li);
      let unk = 0;
      for (let i = 0; i < n; i++) if (this.line[i] === UNKNOWN) unk++;
      if (unk === 0) continue;
      const pls = enumPlacements(clue, this.line.subarray(0, n), BRANCH_CAP + 1);
      if (pls.length >= 2 && pls.length < bestCount) {
        bestCount = pls.length;
        bestLine = li;
        bestPl = pls;
        if (bestCount === 2) break;
      }
    }
    if (bestLine < 0) return null;
    return { line: bestLine, placements: bestPl, count: bestCount };
  }

  // Full probing: for every unknown cell, try both values on a copy and
  // propagate. A value that contradicts forces the other one in the real
  // grid; both contradicting means the grid is dead. Repeats rounds until
  // a round forces almost nothing (the puzzle resists probing) or the node
  // budget runs out. Each probe counts as a search node, so the work is
  // bounded deterministically. Returns 'solved' | 'contradiction' |
  // 'stalled' | 'budget'.
  fullProbe(grid) {
    const { W, H } = this;
    for (let round = 0; round < 30; round++) {
      let forced = 0;
      for (let idx = 0; idx < grid.length; idx++) {
        if (grid[idx] !== UNKNOWN) continue;
        const r = Math.floor(idx / W);
        const c = idx % W;
        let surv = -1;
        let nSurv = 0;
        for (const v of [FILLED, EMPTY]) {
          this.nodes++;
          if (this.nodes > this.nodeBudget) { this.budgetHit = true; return 'budget'; }
          const g2 = grid.slice();
          g2[idx] = v;
          if (this.propagate(g2, [r, H + c]) !== 'contradiction') { surv = v; nSurv++; }
        }
        if (nSurv === 0) return 'contradiction';
        if (nSurv === 1) {
          grid[idx] = surv;
          forced++;
          // Keep the grid at a fixed point: without this, every later probe
          // in the round re-runs the cascades of all cells forced so far.
          const stF = this.propagate(grid, [r, H + c]);
          if (stF === 'solved') return 'solved';
          if (stF === 'contradiction') return 'contradiction';
        }
      }
      const st = this.propagate(grid, null);
      if (st === 'solved') return 'solved';
      if (st === 'contradiction') return 'contradiction';
      if (forced < 5) return 'stalled';
    }
    return 'stalled';
  }

  // Probing: for every unknown cell of the most constrained line, try both
  // values on a copy and propagate. A value that contradicts forces the
  // other one in the real grid; both contradicting means the grid is dead.
  // Returns 'contradiction' | 'none' | { forced: [cell indices] }.
  probe(grid) {
    const { W, H } = this;
    const pick = this.pickLine(grid);
    if (!pick) return 'none';
    const { n } = this.readLine(grid, pick.line);
    const lineCells = this.line.slice(0, n); // propagate() below reuses this.line
    const forced = [];
    for (let i = 0; i < n; i++) {
      if (lineCells[i] !== UNKNOWN) continue;
      const idx = pick.line < H ? pick.line * W + i : i * W + (pick.line - H);
      if (grid[idx] !== UNKNOWN) continue; // already forced by an earlier probe's cascade
      const survives = [];
      for (const v of [FILLED, EMPTY]) {
        this.nodes++;
        if (this.nodes > this.nodeBudget) { this.budgetHit = true; return 'contradiction'; }
        const g2 = grid.slice();
        g2[idx] = v;
        const r = Math.floor(idx / W);
        const st = this.propagate(g2, [r, H + (idx % W)]);
        if (st !== 'contradiction') survives.push(v);
      }
      if (survives.length === 0) return 'contradiction';
      if (survives.length === 1) {
        grid[idx] = survives[0];
        forced.push(idx);
        // Keep the grid at a fixed point so later probes stay cheap.
        const r = Math.floor(idx / W);
        const stF = this.propagate(grid, [r, H + (idx % W)]);
        if (stF === 'contradiction') return 'contradiction';
      }
    }
    return forced.length > 0 ? { forced } : 'none';
  }

  // Apply a placement (full 0/1 line values) to a line of the grid.
  applyPlacement(grid, lineIdx, placement) {
    const { W, H } = this;
    if (lineIdx < H) {
      for (let c = 0; c < W; c++) grid[lineIdx * W + c] = placement[c];
    } else {
      const c = lineIdx - H;
      for (let r = 0; r < H; r++) grid[r * W + c] = placement[r];
    }
  }

  // Crossing lines of a line: the lines that intersect it.
  crossingLines(lineIdx) {
    const { W, H } = this;
    if (lineIdx < H) return Array.from({ length: W }, (_, c) => H + c);
    return Array.from({ length: H }, (_, r) => r);
  }

  dfs(grid, seedLines, depth = 0) {
    this.nodes++;
    if (this.nodes > this.nodeBudget) { this.budgetHit = true; return false; }
    let state = this.propagate(grid, seedLines);
    if (state === 'contradiction') return false;
    if (state === 'solved') return true;
    // Probing loop: force whatever probing proves, then re-propagate.
    for (;;) {
      const pr = this.probe(grid);
      if (pr === 'contradiction') return false;
      if (pr === 'none') break;
      if (this.budgetHit) return false;
      const seeds = [];
      const seen = new Set();
      for (const idx of pr.forced) {
        const r = Math.floor(idx / this.W);
        const c = idx % this.W;
        if (!seen.has(r)) { seen.add(r); seeds.push(r); }
        if (!seen.has(this.H + c)) { seen.add(this.H + c); seeds.push(this.H + c); }
      }
      state = this.propagate(grid, seeds);
      if (state === 'contradiction') return false;
      if (state === 'solved') return true;
    }
    // Branch on the line with the fewest placements, when it is cheap.
    const branch = this.pickBranchLine(grid);
    if (branch && branch.count <= BRANCH_CAP) {
      const seeds = this.crossingLines(branch.line);
      for (const pl of branch.placements) {
        const g2 = grid.slice();
        this.applyPlacement(g2, branch.line, pl);
        if (this.dfs(g2, seeds, depth + 1)) { grid.set(g2); return true; }
        if (this.budgetHit) return false;
      }
      return false;
    }
    // Otherwise fall back to branching on a single unknown cell of the
    // most constrained line.
    const pick = this.pickLine(grid);
    if (!pick) return true;
    const idx = pick.first;
    const r = Math.floor(idx / this.W);
    for (const v of [FILLED, EMPTY]) {
      const g2 = grid.slice();
      g2[idx] = v;
      if (this.dfs(g2, [r, this.H + (idx % this.W)], depth + 1)) { grid.set(g2); return true; }
      if (this.budgetHit) return false;
    }
    return false;
  }

  solve(nodeBudget) {
    this.nodeBudget = nodeBudget;
    this.nodes = 0;
    this.budgetHit = false;
    const st0 = this.propagate(this.grid, null);
    if (st0 === 'solved') return { solved: true, nodes: this.nodes, budgetHit: false };
    if (st0 === 'contradiction') return { solved: false, nodes: this.nodes, budgetHit: false };
    const pr = this.fullProbe(this.grid);
    if (pr === 'solved') return { solved: true, nodes: this.nodes, budgetHit: false };
    if (pr === 'contradiction' || pr === 'budget') return { solved: false, nodes: this.nodes, budgetHit: this.budgetHit };
    // Probing stalled: DFS only stands a chance when few cells are left.
    let unknowns = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) unknowns++;
    if (unknowns > 1000) return { solved: false, nodes: this.nodes, budgetHit: false };
    const ok = this.dfs(this.grid, null);
    return { solved: ok, nodes: this.nodes, budgetHit: this.budgetHit };
  }
}

// Node budget per puzzle, scaled by size: enough for the big puzzles to
// search, small enough that the whole 10-puzzle set stays far inside the
// 60 s wall on a 1-CPU sandbox. One node is one DFS call or one probe.
function nodeBudgetFor(width, height) {
  const cells = width * height;
  if (cells <= 700) return 6000;
  if (cells <= 1200) return 25000;
  if (cells <= 2200) return 70000;
  return 14000;
}

// --------------------------------------------------------------------- main
function parsePuzzle(text) {
  const lines = text.split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const parseClue = (s) => {
    const t = (s ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rowClues = [];
  for (let r = 0; r < height; r++) rowClues.push(parseClue(lines[1 + r]));
  const colClues = [];
  for (let c = 0; c < width; c++) colClues.push(parseClue(lines[1 + height + c]));
  return { width, height, rowClues, colClues };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const results = [];
for (const id of readdirSync(I).sort()) {
  const { width, height, rowClues, colClues } = parsePuzzle(
    readFileSync(join(I, id, 'puzzle.txt'), 'utf8'),
  );
  const p = new Puzzle(width, height, rowClues, colClues);
  const res = p.solve(nodeBudgetFor(width, height));
  const rows = [];
  for (let r = 0; r < height; r++) {
    let line = '';
    for (let c = 0; c < width; c++) line += p.grid[r * width + c] === FILLED ? '#' : '.';
    rows.push(line);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
  results.push(`${id} ${width}x${height} solved=${res.solved} nodes=${res.nodes} budgetHit=${res.budgetHit}`);
}
// One deterministic summary line on stderr (never part of the outputs).
process.stderr.write(results.join('\n') + '\n');
