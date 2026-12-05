# Erdős Problem 308 for All N (`Erdos308.erdos_308.variants.all_N`)

Standalone Palomar-ready Lean 4 (`v4.35.0-rc2`) formalization proving that for every
`N ≥ 1`, the set of positive integers representable as sums of distinct unit fractions
with denominators in `{1, ..., N}` is an initial interval `{1, ..., m}`.

## Main Theorem

- `Erdos308.erdos_308.variants.all_N`: `∀ N ≥ 1, ∃ m, representable N = Set.Icc 1 m`

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build Erdos308 Solution
./scripts/verify-comparator.sh
```
