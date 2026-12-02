# Nonogram Solver

Entry for make.fun competition `nonogram-solver-01-run-20261202` (Build the
best nonogram solver, 2 December 2026).

`main.ts` (Node 22, no dependencies) reads the 10 puzzles of a set from
`/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt` for each:
one line per row, `#` for a filled cell and `.` for an empty one.

## How it solves

- **Exact line solving** by forward/backward dynamic programming over each
  line's placements: every cell all fitting placements agree on is set.
  Propagation runs to a fixed point with dirty-line tracking.
- **Cell probing**: each unknown cell is tried both ways; a value that
  contradicts is ruled out, and cells both trials agree on are set.
- **Line probing**: for the most constrained lines, every placement is tried
  with full propagation; placements that contradict are dropped, and cells
  all surviving placements agree on are set.
- **Depth-first search** branching on the placements of the line with the
  fewest placements (falling back to a single cell when a line has too many
  placements to enumerate).

## Determinism and budget

The search is cut off by a counted work budget (number of line solves),
never by the wall clock, so two runs on the same set write identical bytes.
The whole set shares one budget of 700,000 line solves (about 18 s on the
development machine, well inside the 60 s wall), split across the puzzles
smallest-first with unused budget rolling over. A puzzle that exhausts its
share is still answered in the stated format (all-empty grid) so the entry
always passes the format gate.

## Practice results

On the kit's practice set: 6 of 10 puzzles solved (i001–i006), score
600,000, all 10 instances answered in format. The four 60–70 puzzles need
far more search than the wall budget allows; the kit's own reference solver
fails them too at a 2,000,000 line-solve budget.

## License

MIT (see LICENSE).
