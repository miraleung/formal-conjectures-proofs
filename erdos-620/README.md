# Erdős Problem 620 (`Erdos620.erdos_620`)

Standalone Palomar-ready Lean 4 (`v4.35.0-rc2`) formalization proving
`f(n) = Θ(√(n log n))` for the Erdős–Rogers function `f_{3,4}(n)`.

## Main Theorem

- `Erdos620.erdos_620` (with `Erdos620.erdos_620.answer`)

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build Erdos620 Solution
./scripts/verify-comparator.sh
```
