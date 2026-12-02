# Nonogram Solver

A nonogram solver written for the make.fun competition
`nonogram-solver-01-run-20261202`. One program, `main.ts` (Node 22, no
dependencies), answers all 10 puzzles of a set in a single run.

## How it works

1. **Exact line solving.** For each row and column, dynamic programming
   over block placements computes, for every cell, whether it can be filled
   and whether it can be empty in some completion consistent with the clue
   and the known cells. Cells forced one way in every completion are
   deduced.
2. **Propagation.** A queue re-solves only the lines a changed cell touches,
   until a fixed point, a contradiction, or a full solution.
3. **Full probing.** For every unknown cell, both values are tried on a copy
   and propagated; a value that contradicts is ruled out. Rounds repeat
   while they keep forcing cells, and stop early on puzzles that resist
   probing. (The randomly planted puzzles resist plain line solving almost
   completely, so probing does most of the work.)
4. **Search.** When propagation and probing stall with few cells left, the
   solver branches on a whole line — the one with the fewest consistent
   placements — trying each placement in turn, falling back to branching on
   a single unknown cell when a line has too many placements.
5. **Deterministic budget.** The search budget is a node count (DFS calls
   plus probes), never the wall clock, scaled per puzzle by its size — so
   two executions produce byte-identical output. If the budget runs out,
   the best partial grid is emitted with unknowns left empty, so the answer
   is always in the required format.

## Local result (practice set)

- Score **600,000** (6 of 10 puzzles solved: i001–i006; the four 60–70
  puzzles resist probing and search within budget)
- House baseline on the same set: 200,000 (2 of 10)
- Wall time 6.2 s of the 60 s budget; two grade-local executions
  reproduced byte for byte.

## Run

```
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`) and writes
`/output/<id>/solution.txt` (`#` filled, `.` empty, one line per row).
