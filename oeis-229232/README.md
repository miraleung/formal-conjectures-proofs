# OEIS A229232 Conjectures 4 and 5 (Lean 4)

Standalone [Palomar](https://submit.palomar-registry.org/) Lean 4 project proving
`OeisA229232.conjecture_4` and `OeisA229232.conjecture_5` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/OEIS/229232.lean`).

## Statement

For every finite field $F$ with $|F| = q > 7$ elements, there exist circular
permutations of $F^\times$ whose adjacent products $a_i a_{i+1} - 1$
(`conjecture_4`) and $b_i b_{i+1} + 1$ (`conjecture_5`) are all primitive
elements of $F$.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake --wfail build Oeis229232 Solution
./scripts/verify-comparator.sh
```

Register at https://submit.palomar-registry.org/ using `oeis-229232/comparator.json`.
