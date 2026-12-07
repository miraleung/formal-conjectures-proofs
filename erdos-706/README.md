# Disproof of Erdős Problem 706

Standalone Lean 4 formalization disproving **Erdős Problem 706** (`Erdos706.erdos_706` in `google-deepmind/formal-conjectures`): there is no fixed $C \in \mathbb{N}$ such that for all sufficiently large $r$, every finite planar distance graph determined by $r$ positive distances has chromatic number at most $r^C$.

## Proof Architecture

- `Erdos706/Defs.lean`: Standalone definition of `SimpleGraph.DistancePlaneGraph`.
- `Erdos706/Ws38/*`: Algebraic plane $(E_{\mathrm{alg}}, K_{\mathrm{alg}})$, compact dual $D$, 1D Bochner theorem, line integration, measurable center, compact towers, relative singularity, conditional multiplicative averages, number-field unit-direction bases, Haar rigidity, spectral transfer, and bridge to Erdős 706.
- `Erdos706/Ws38Cert.lean`: Elementary Bessel $J_0$ certificate estimates and asymptotic closing lemma.
- `Solution.lean`: Proves `Erdos706.erdos_706` matching `Challenge.lean` definitionally with zero `sorry` and standard axioms only.

## References

- Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, *Erdős problem 706 and uniform multiscale refinements*, [hexagon:2611.00779v1](https://hexagonmath.org/2611.00779).
- Paul Erdős, *On the combinatorial problems which I would most like to see solved*, Combinatorica 1(1) (1981), 25–42 ([doi:10.1007/BF02579174](https://doi.org/10.1007/BF02579174)); [Erdős Problem 706](https://www.erdosproblems.com/706).
- Boris Bukh, *Measurable sets with excluded distances*, Geometric and Functional Analysis 18 (2008), 668–697 ([doi:10.1007/s00039-008-0673-8](https://doi.org/10.1007/s00039-008-0673-8)).

## Build & Verify

Toolchain: `leanprover/lean4:v4.35.0-rc2`.

```bash
lake build Challenge
lake --wfail build Erdos706 Solution
./scripts/verify-comparator.sh
```

Packaged for submission to [Palomar Registry](https://palomar-registry.org/).

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-706/comparator.json`.
