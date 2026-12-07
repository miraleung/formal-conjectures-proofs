# OEIS A229232 Conjectures 4 and 5 (Lean 4)

Standalone [Palomar](https://palomar-registry.org/) Lean 4 project proving
`OeisA229232.conjecture_4` and `OeisA229232.conjecture_5` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/OEIS/229232.lean`).

## Statement

For every finite field $F$ with $|F| = q > 7$ elements, there exist circular
permutations of $F^\times$ whose adjacent products $a_i a_{i+1} - 1$
(`conjecture_4`) and $b_i b_{i+1} + 1$ (`conjecture_5`) are all primitive
elements of $F$.

## References

- Sai Smaran S B, *Primitive-Product Circular Permutations over Finite Fields: The Shifts Minus One and Plus One in Sun's Conjecture*, [hexagon:2611.01223v1](https://hexagonmath.org/2611.01223v1) (CC-BY-4.0).
- Zhi-Wei Sun, [arXiv:1309.1679](https://arxiv.org/abs/1309.1679) and [OEIS A229232](https://oeis.org/A229232).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake --wfail build Oeis229232 Solution
./scripts/verify-comparator.sh
```

Packaged for submission to [Palomar Registry](https://palomar-registry.org/) using `oeis-229232/comparator.json`.

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `oeis-229232/comparator.json`.
