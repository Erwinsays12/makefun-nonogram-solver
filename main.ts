// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Original implementation: exact line solving by forward/backward dynamic
// programming over each line's placements, propagation to a fixed point,
// single-cell probing (try a cell both ways, keep what both trials agree on
// or what a contradiction rules out), line probing (try every placement of
// the most constrained lines, drop the ones that contradict, keep what the
// survivors agree on), and depth-first search that branches on the
// placements of the line with the fewest placements.
//
// Deterministic by construction: the search is cut off by a counted work
// budget (number of line solves), never by the wall clock, so two runs on
// the same set write identical bytes. The program reads no clock, no
// environment variation, and no files outside /input and /bot.
//
// Usage (as the grader runs it): node /bot/main.ts
// Locally: MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Line solving
// ---------------------------------------------------------------------------

// Module-level scratch, reused by every solveLine call (single-threaded,
// no reentrancy: solveLine never runs while another solveLine is live).
// Lines are at most 70 cells; clues at most ~35 blocks.
const MAXL = 70;
const MAXK = 36;
const _emptyPref = new Int32Array(MAXL + 1);
const _filledPref = new Int32Array(MAXL + 1);
const _fwd = new Uint8Array(MAXK * (MAXL + 1));
const _bwd = new Uint8Array(MAXK * (MAXL + 2));
const _canEmpty = new Uint8Array(MAXL);
const _canFill = new Uint8Array(MAXL);
const _diff = new Int32Array(MAXL + 1);
// Placement counts can be large: a dedicated wide counter array (the
// boolean fwd DP's Uint8Array would wrap past 255).
const _ways = new Int32Array(MAXK * (MAXL + 1));

// Solve one line exactly: `line` (cells) against `clue` (block lengths).
// Writes into `out` every cell all fitting placements agree on, and answers
// true; answers false when no placement fits (a contradiction).
// Forward/backward DP: fwd[j][i] = blocks 0..j-1 fit in [0, i);
// bwd[j][i] = blocks j..k-1 fit in [i, L).
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const emptyPref = _emptyPref;
  const filledPref = _filledPref;
  for (let i = 0; i < L; i++) {
    emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;
  const noFilled = (a, b) => filledPref[b] - filledPref[a] === 0;

  const W1 = L + 1;
  const fwd = _fwd;
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  // Boundary cells the DP loops never write (reused scratch must not
  // carry stale values from an earlier call): no blocks fit in 0 cells.
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      // cell i-1 left empty: first j blocks fit in [0, i-1) and i-1 is not filled
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        // block j-1 ends exactly at i (occupies [s, i))
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;

  const W2 = L + 2;
  const bwd = _bwd;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  // Boundary cells the DP loops never write: blocks j..k-1 cannot fit in
  // the empty suffix starting at L (unless j === k, handled above).
  for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      // cell i left empty: blocks j.. fit in [i+1, L) and i is not filled
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        // block j starts exactly at i (occupies [i, e))
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }

  // canEmpty[c]: some placement leaves cell c empty (split after j blocks).
  const canEmpty = _canEmpty;
  const canFill = _canFill;
  const diff = _diff;
  for (let c = 0; c < L; c++) {
    canEmpty[c] = 0;
    canFill[c] = 0;
    diff[c] = 0;
  }
  diff[L] = 0;
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  // canFill via a difference array over block placements: a cell is filled
  // by some placement iff some block's placement covers it.
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0
        ? fwd[s] === 1
        : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1
        ? bwd[k * W2 + e] === 1
        : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      diff[s]++;
      diff[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += diff[c];
    canFill[c] = run > 0 ? 1 : 0;
  }
  for (let c = 0; c < L; c++) {
    const f = canFill[c] === 1;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// Count the placements of `line` against `clue` consistent with the known
// cells, stopping as soon as the count exceeds `cap` (returns cap+1 then).
// Counting DP over blocks: ways[j][i] = ways to place first j blocks in
// [0, i).
function countPlacements(line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  const W1 = L + 1;
  const ways = _ways; // Int32Array: counts may exceed 255
  for (let i = 0; i <= L; i++) ways[i] = 0;
  // j = 0: one way (all empty) iff no filled cell in [0, i)
  let filled = 0;
  for (let i = 0; i <= L; i++) {
    if (i > 0 && line[i - 1] === FILLED) filled++;
    ways[i] = filled === 0 ? 1 : 0;
  }
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 0; i <= L; i++) {
      let acc = 0;
      // cell i-1 empty (when i > 0)
      if (i > 0 && line[i - 1] !== FILLED) acc = ways[base + i - 1];
      // block j-1 ends at i
      const s = i - len;
      if (s >= 0) {
        let ok = true;
        for (let c = s; c < i; c++) {
          if (line[c] === EMPTY) { ok = false; break; }
        }
        if (ok) {
          if (j === 1) acc += ways[s];
          else if (s >= 1 && line[s - 1] !== FILLED) acc += ways[prev + s - 1];
        }
      }
      if (acc > cap) acc = cap + 1;
      ways[base + i] = acc;
    }
  }
  return ways[k * W1 + L];
}

// Enumerate the placements of `line` against `clue` (at most `cap` of
// them) as full line arrays. Assumes at least one placement exists.
function enumPlacements(line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  const out = [];
  const cur = new Int8Array(L).fill(EMPTY);
  const rec = (j, pos) => {
    if (out.length >= cap) return;
    if (j === k) {
      // remaining cells must hold no filled cell; pos-1 is the separator
      // cell just after the last block, which the placement leaves empty
      for (let c = Math.max(0, pos - 1); c < L; c++) if (line[c] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    for (let s = pos; s + len <= L; s++) {
      // gap [pos, s) must hold no filled cell; cell s-1 (if s > pos... the
      // separator) is empty by construction of cur
      let ok = true;
      for (let c = pos; c < s; c++) if (line[c] === FILLED) { ok = false; break; }
      if (!ok) break; // a filled cell in the gap blocks every later start too
      for (let c = s; c < s + len; c++) if (line[c] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      // separator after the block (unless last block): must not be filled
      if (j < k - 1 && s + len < L && line[s + len] === FILLED) continue;
      for (let c = s; c < s + len; c++) cur[c] = FILLED;
      rec(j + 1, s + len + 1);
      for (let c = s; c < s + len; c++) cur[c] = EMPTY;
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}

// ---------------------------------------------------------------------------
// Whole-grid propagation
// ---------------------------------------------------------------------------

const _rowBuf = new Int8Array(MAXL);
const _rowOut = new Int8Array(MAXL);
const _colBuf = new Int8Array(MAXL);
const _colOut = new Int8Array(MAXL);

// Line solving to a fixed point on `grid` (changed in place).
// `budget` is a shared {work, limit} counter; stops with 'stuck' at the limit.
// Returns {status: 'solved' | 'stuck' | 'contradiction'}.
function lineSolve(puzzle, grid, budget, dirtyRows, dirtyCols) {
  const W = puzzle.width;
  const H = puzzle.height;
  const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
  const rowBuf = _rowBuf.subarray(0, W);
  const rowOut = _rowOut.subarray(0, W);
  const colBuf = _colBuf.subarray(0, H);
  const colOut = _colOut.subarray(0, H);

  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++budget.work > budget.limit) return { status: 'stuck' };
      if (!solveLine(rowBuf, puzzle.rows[y], rowOut)) return { status: 'contradiction' };
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++budget.work > budget.limit) return { status: 'stuck' };
      if (!solveLine(colBuf, puzzle.cols[x], colOut)) return { status: 'contradiction' };
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] === UNKNOWN) return { status: 'stuck' };
  }
  return { status: verify(puzzle, grid) ? 'solved' : 'contradiction' };
}

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function verify(puzzle, grid) {
  const W = puzzle.width;
  const H = puzzle.height;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), puzzle.rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = new Int8Array(H);
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(lineClue(col), puzzle.cols[x])) return false;
  }
  return true;
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// One trial: set `cell` to `value` on a copy and line-solve from its
// row/column only. Returns {grid, status}.
function trial(puzzle, grid, cell, value, budget) {
  const W = puzzle.width;
  const H = puzzle.height;
  const g = grid.slice();
  g[cell] = value;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const r = lineSolve(puzzle, g, budget, dr, dc);
  return { grid: g, status: r.status };
}

// Probing on `grid` (changed in place): line solving, then each unknown cell
// tried both ways; a value that contradicts is ruled out, the cells both
// trials agree on are set; repeat until a full pass moves nothing.
function probe(puzzle, grid, budget) {
  let r = lineSolve(puzzle, grid, budget);
  if (r.status !== 'stuck') return r;
  for (let moved = true; moved; ) {
    moved = false;
    if (budget.work > budget.limit) return { status: 'stuck' };
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const a = trial(puzzle, grid, cell, FILLED, budget);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return { status: 'solved' };
      }
      const b = trial(puzzle, grid, cell, EMPTY, budget);
      if (budget.work > budget.limit) return { status: 'stuck' };
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return { status: 'solved' };
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') {
        return { status: 'contradiction' };
      }
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          r = lineSolve(puzzle, grid, budget);
          if (r.status !== 'stuck') return r;
        }
      }
      if (changed) moved = true;
      if (budget.work > budget.limit) return { status: 'stuck' };
    }
  }
  return { status: 'stuck' };
}

// The lines with the fewest placements (up to `cap` each, at most
// `maxLines` of them), sorted by placement count. Each entry carries the
// line's current cells.
function candidateLines(puzzle, grid, cap, maxLines) {
  const W = puzzle.width;
  const H = puzzle.height;
  const out = [];
  const consider = (isRow, index, clue, len, get) => {
    const cells = new Int8Array(len);
    let unk = 0;
    for (let i = 0; i < len; i++) {
      cells[i] = get(i);
      if (cells[i] === UNKNOWN) unk++;
    }
    if (unk === 0) return;
    // countPlacements returns cap+1 when the true count exceeds cap; only
    // a line whose true count fits the cap may be line-probed (a truncated
    // placement list must never prove a contradiction or an intersection).
    const n = countPlacements(cells, clue, cap);
    if (n >= 2 && n <= cap) out.push({ isRow, index, placements: n, cells });
  };
  for (let y = 0; y < H; y++) consider(true, y, puzzle.rows[y], W, (x) => grid[y * W + x]);
  for (let x = 0; x < W; x++) consider(false, x, puzzle.cols[x], H, (y) => grid[y * W + x]);
  out.sort((a, b) => a.placements - b.placements);
  return out.slice(0, maxLines);
}

// Line probing on `grid` (changed in place): for each of the most
// constrained lines, try every placement with full propagation; drop the
// placements that contradict, and set every cell all surviving placements
// agree on. Repeats while it moves cells. Returns {status} like lineSolve.
function lineProbe(puzzle, grid, budget) {
  const W = puzzle.width;
  for (let round = 0; round < LINE_PROBE_ROUNDS; round++) {
    if (budget.work > budget.limit) return { status: 'stuck' };
    const cands = candidateLines(puzzle, grid, LINE_PROBE_CAP, LINE_PROBE_LINES);
    if (cands.length === 0) return { status: 'stuck' };
    let moved = false;
    for (const cand of cands) {
      if (budget.work > budget.limit) return { status: 'stuck' };
      const clue = cand.isRow ? puzzle.rows[cand.index] : puzzle.cols[cand.index];
      const len = cand.isRow ? W : puzzle.height;
      const placements = enumPlacements(cand.cells, clue, LINE_PROBE_CAP);
      if (placements.length < 2) continue;
      const survivors = [];
      for (const p of placements) {
        if (budget.work > budget.limit) return { status: 'stuck' };
        const g = grid.slice();
        if (cand.isRow) {
          for (let x = 0; x < len; x++) g[cand.index * W + x] = p[x];
        } else {
          for (let y = 0; y < len; y++) g[y * W + cand.index] = p[y];
        }
        const r = lineSolve(puzzle, g, budget);
        if (budget.work > budget.limit) return { status: 'stuck' };
        if (r.status === 'contradiction') continue;
        if (r.status === 'solved') {
          grid.set(g);
          return { status: 'solved' };
        }
        survivors.push(g);
      }
      if (survivors.length === 0) return { status: 'contradiction' };
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const v = survivors[0][i];
        if (v === UNKNOWN) continue;
        let agree = true;
        for (let s = 1; s < survivors.length; s++) {
          if (survivors[s][i] !== v) { agree = false; break; }
        }
        if (agree) {
          grid[i] = v;
          moved = true;
        }
      }
    }
    if (!moved) return { status: 'stuck' };
    const r = lineSolve(puzzle, grid, budget);
    if (r.status !== 'stuck') return r;
  }
  return { status: 'stuck' };
}

// The line (row or column) with the fewest placements consistent with its
// known cells (counted up to PLACEMENT_CAP), and its placements. A line
// with few placements pins down a whole row or column at once, which is
// far stronger than branching on one cell. Returns null when no unknown
// cell is left.
function branchLine(puzzle, grid) {
  const W = puzzle.width;
  const H = puzzle.height;
  let best = null;
  const consider = (isRow, index, clue, len, get) => {
    const cells = new Int8Array(len);
    let unk = 0;
    let first = -1;
    for (let i = 0; i < len; i++) {
      cells[i] = get(i);
      if (cells[i] === UNKNOWN) {
        unk++;
        if (first < 0) first = i;
      }
    }
    if (unk === 0) return;
    const n = countPlacements(cells, clue, PLACEMENT_CAP);
    if (!best || n < best.placements) {
      best = { isRow, index, placements: n, firstCell: isRow ? index * W + first : first * W + index, cells };
      if (n <= 2) return 'stop';
    }
    return undefined;
  };
  for (let y = 0; y < H; y++) {
    if (consider(true, y, puzzle.rows[y], W, (x) => grid[y * W + x]) === 'stop') break;
  }
  if (!best || best.placements > 2) {
    for (let x = 0; x < W; x++) {
      if (consider(false, x, puzzle.cols[x], H, (y) => grid[y * W + x]) === 'stop') break;
    }
  }
  return best;
}

// Depth-first search for one solution. At each node, after propagation,
// branch on the placements of the sparsest line (when it has few), else on
// a single cell of that line. Probing runs only at the root, and only when
// few cells are still unknown. Returns {grid|null, complete}.
function search(puzzle, budget) {
  let out = false;
  let solution = null;

  const visit = (grid, depth) => {
    if (out || solution) return;
    // Settle the node: plain line solving, then line probing (try every
    // placement of the most constrained lines), then cell probing when
    // the grid is small enough for it to pay.
    let status;
    {
      const r = lineSolve(puzzle, grid, budget);
      if (budget.work > budget.limit) { out = true; return; }
      if (r.status === 'contradiction') return;
      if (r.status === 'solved') { solution = grid; return; }
      status = 'stuck';
    }
    if (status === 'stuck' && depth <= LINE_PROBE_DEPTH) {
      const r = lineProbe(puzzle, grid, budget);
      if (budget.work > budget.limit) { out = true; return; }
      if (r.status === 'contradiction') return;
      if (r.status === 'solved') { solution = grid; return; }
    }
    if (status === 'stuck' && depth <= PROBE_DEPTH && countUnknown(grid) <= PROBE_MAX_UNKNOWN) {
      const r = probe(puzzle, grid, budget);
      if (budget.work > budget.limit) { out = true; return; }
      if (r.status === 'contradiction') return;
      if (r.status === 'solved') { solution = grid; return; }
    }

    const W = puzzle.width;
    const line = branchLine(puzzle, grid);
    if (!line) return;
    const len = line.isRow ? W : puzzle.height;
    if (line.placements > 1 && line.placements <= PLACEMENT_CAP) {
      const placements = enumPlacements(line.cells, line.isRow ? puzzle.rows[line.index] : puzzle.cols[line.index], PLACEMENT_CAP);
      for (const p of placements) {
        const g = grid.slice();
        if (line.isRow) {
          for (let x = 0; x < len; x++) g[line.index * W + x] = p[x];
        } else {
          for (let y = 0; y < len; y++) g[y * W + line.index] = p[y];
        }
        visit(g, depth + 1);
        if (out || solution) return;
      }
    } else {
      // Too many placements: branch on one cell of the most constrained line.
      for (const v of [FILLED, EMPTY]) {
        const g = grid.slice();
        g[line.firstCell] = v;
        visit(g, depth + 1);
        if (out || solution) return;
      }
    }
  };

  visit(new Int8Array(puzzle.width * puzzle.height), 0);
  return { grid: solution, complete: !out };
}

// ---------------------------------------------------------------------------
// Puzzle I/O
// ---------------------------------------------------------------------------

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) {
      row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Main: one run over the whole set, work-budgeted (never clock-budgeted).
// ---------------------------------------------------------------------------

// Total work budget for the set, in line solves. Calibrated locally so the
// slowest practice execution stays well inside the 60 s wall on this VM,
// with headroom for the slower grading sandbox and a harder scored set.
const TOTAL_WORK_BUDGET = 700000;
// Branch on a line's placements when it has at most this many.
const PLACEMENT_CAP = 64;
// Probe at nodes up to this depth (999 = every node), and only when at most
// this many cells are still unknown (probing a huge grid does not pay).
const PROBE_DEPTH = 999;
const PROBE_MAX_UNKNOWN = 100000;
// Line probing: try the placements of the most constrained lines.
// (cap per line, lines per round, rounds per node, max node depth)
const LINE_PROBE_CAP = 16;
const LINE_PROBE_LINES = 6;
const LINE_PROBE_ROUNDS = 3;
const LINE_PROBE_DEPTH = 999;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({
  id,
  puzzle: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')),
}));
// Smallest first, so small puzzles bank their answers before the big ones
// draw on the shared budget.
puzzles.sort((a, b) => a.puzzle.width * a.puzzle.height - b.puzzle.width * b.puzzle.height);

const budget = { work: 0, limit: TOTAL_WORK_BUDGET };
let remainingPuzzles = puzzles.length;

for (const { id, puzzle } of puzzles) {
  const area = puzzle.width * puzzle.height;
  // This puzzle's share: at least 100k work (the medium puzzles need
  // ~80k), or an equal split of what is left, whichever is larger;
  // unused budget rolls over to the puzzles after it.
  const share = Math.max(100000, Math.ceil((budget.limit - budget.work) / remainingPuzzles));
  const local = { work: budget.work, limit: budget.work + share };
  const { grid } = search(puzzle, local);
  budget.work = local.work;
  remainingPuzzles -= 1;
  const answer = grid ?? new Int8Array(area); // unsolved: all-empty, valid format
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, answer));
}
