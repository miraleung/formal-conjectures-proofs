# Almost-Everywhere Pointwise Lower Bound for Lebesgue Functions (Erdős Problem 1132 Part ii)

Standalone Lean 4 / Mathlib (`v4.35.0-rc2`) proof of `Erdos1132.erdos_1132.parts.ii`, matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1132.lean) verbatim.

## Theorem

For every injective sequence of nodes $x_0, x_1, \dots \in [-1, 1]$, for Lebesgue-almost every $t \in (-1, 1)$ and every $\varepsilon > 0$, there exist infinitely many $n \in \mathbb{N}$ such that
$$L_n(x, t) \ge \left(\frac{2}{\pi} - \varepsilon\right) \log n.$$
The proof is a clean-room Lean 4 formalization of Qiyuan Gu's Cauchy-transform, Chebyshev cancellation, harmonic-measure overlap, and symmetrized Poisson-kernel argument, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- Qiyuan Gu, *Sharp pointwise bounds for Lebesgue functions and Erdős Problem 1132*, [hexagon:2612.00152v1](https://hexagonmath.org/abs/2612.00152) (2026).
- Paul Erdős, *Problems and results on the convergence and divergence properties of the Lagrange interpolation polynomials and some extremal problems*, Mathematica (Cluj) 10 (1968), 65–73.
- Paul Erdős, *Problems and results on the theory of interpolation. II*, Acta Math. Acad. Sci. Hungar. 12 (1961), 235–244.
- Terence Tao, *Local Bernstein theory, and lower bounds for Lebesgue constants*, [arXiv:2603.21453](https://arxiv.org/abs/2603.21453) (2026).
- Thomas Bloom, [Erdős Problem #1132](https://www.erdosproblems.com/1132).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build Erdos1132II Solution
./scripts/verify-comparator.sh
```

Packaged for submission to the [Palomar Registry](https://palomar-registry.org/) via `comparator.json`.

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-1132-ii/comparator.json`.
