# Erdős Problem 593 (`Erdos593.erdos_593`)

Standalone Palomar-ready Lean 4 (`v4.35.0-rc2`) formalization resolving Erdős Problem 593
($500 prize) and all five open companion theorems.

## Main Theorems

- `Erdos593.erdos_593` (with `Erdos593.erdos_593.answer`)
- `Erdos593.erdos_593.variants.obligatory_implies_two_colorable`
- `Erdos593.erdos_593.variants.two_colorable_implies_obligatory`
- `Erdos593.erdos_593.variants.common_pair_not_obligatory`
- `Erdos593.erdos_593.variants.graph_case_bipartite_obligatory`
- `Erdos593.erdos_593.variants.graph_case_no_odd_cycle`

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build Erdos593 Solution
./scripts/verify-comparator.sh
```
