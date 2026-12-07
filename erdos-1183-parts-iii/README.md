# Erdős Problem 1183, Part (iii)

Unconditional Lean 4 proof of `Erdos1183.erdos_1183.parts.iii` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1183.lean).

## Overview

- **Superpolynomial lower bound (`Erdos1183.Lower`)**: Inductive $k$-cube Ramsey lemma, exact double-counting over $D$-subsets, and permutation alignment yield a monochromatic union-closed family of size $\Omega_k(n^k)$ for every integer $k \ge 1$.
- **Subexponential upper bound (`Erdos1183.Upper`)**: Periodic cardinality-band $2$-colouring bounds the VC-dimension of any monochromatic union-closed family and applies the Sauer-Shelah lemma to force size strictly below $(1 + \varepsilon)^n$.

## Verification

```bash
lake build Challenge
lake --wfail build Erdos1183 Solution
./scripts/verify-comparator.sh
```

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-1183-parts-iii/comparator.json`.
