# Erdős Problem 36 Improved Upper Bound (`Erdos36.erdos_36.variants.upper`)

Standalone Palomar-ready Lean 4 (`v4.35.0-rc2`) formalization proving an improved upper
bound for Erdős's minimum overlap problem:
`limsup M(n)/n ≤ 342807127 / 900000000 < 0.380926853433087`.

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
