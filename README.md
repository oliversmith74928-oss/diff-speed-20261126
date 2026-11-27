# Diff two texts faster

A faster drop-in for make.fun's makefun-diff 1.0.0: the same patch, the same
edit script (Myers, deletion preferred on ties), computed over integer line
ids with flat V-arrays, a diamond-restricted search behind a tight greedy
upper bound, and backtracking — about 4x faster than the house baseline on
the practice set, with byte-identical answers.

`main.ts` is the harness program: it reads `/input/cases.json`, answers each
case with `run()` from `solve.js`, and writes `/output/answers.json`.

[![make.fun](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/oliversmith74928-oss/diff-speed-20261126/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/oliversmith74928-oss/diff-speed-20261126/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)
