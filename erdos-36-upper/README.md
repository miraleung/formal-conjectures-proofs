# Erdős Problem 36 Improved Upper Bound (`Erdos36.erdos_36.variants.upper`)

Standalone Palomar-ready Lean 4 (`v4.35.0-rc2`) formalization proving an upper
bound for Erdős's minimum overlap problem improving the `0.380926853433087`
benchmark codified in `FormalConjectures/ErdosProblems/36.lean` (AlphaEvolve):
`limsup M(n)/n ≤ 342807127 / 900000000 < 0.380926853433087`
(note that a tighter informal bound `< 0.380876` was subsequently reported by TTT-Discover).

## Main Theorem

- `Erdos36.erdos_36.variants.upper.answer`: `(342807127 : ℝ) / 900000000`
- `Erdos36.erdos_36.variants.upper`: `∃ c < 0.380926853433087, atTop.limsup MinOverlapQuotient ≤ c ∧ c = erdos_36.variants.upper.answer`

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build Erdos36 Solution
./scripts/verify-comparator.sh
```

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-36-upper/comparator.json`.
