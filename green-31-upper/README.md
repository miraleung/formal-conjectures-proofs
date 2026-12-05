# Green's Open Problem 31 Improved Upper Bound (`Green31.green_31.variants.upper_eventually`, `Green31.green_31.upper`)

Standalone Palomar-ready Lean 4 (`v4.35.0-rc2`) formalization proving
`F(N) ≤ √N + (47141 / 50000) * N^(1/4)` eventually (`0.94282 < 0.94349`) for the
maximum Sidon subset of `{1, ..., N}`.

## Main Theorems

- `Green31.green_31.upper` (with `Green31.green_31.upper.answer`)
- `Green31.green_31.variants.upper_eventually` (with `Green31.green_31.variants.upper_eventually.answer`)

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build Green31 Solution
./scripts/verify-comparator.sh
```
