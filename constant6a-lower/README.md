# Tao's Optimization Constant 6a Improved Lower Bound (`Constant6a.c6a_lower_bound_improved`)

Standalone Palomar-ready Lean 4 (`v4.35.0-rc2`) formalization proving `0.38272 < Constant6a.C6a`
(Frankl's union-closed sets conjecture lower bound) via `1531 / 4000 = 0.38275 <= C6a`.

## Main Theorem

- `Constant6a.c6a_lower_bound_improved`: `0.38272 < C6a`

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build Constant6a Solution
./scripts/verify-comparator.sh
```
