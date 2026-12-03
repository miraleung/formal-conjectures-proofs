# Disproof of Erdős Problem 706

Standalone Lean 4 formalization disproving **Erdős Problem 706** (`Erdos706.erdos_706` in `google-deepmind/formal-conjectures`): there is no fixed $C \in \mathbb{N}$ such that for all sufficiently large $r$, every finite planar distance graph avoiding $r$ positive distances has chromatic number at most $r^C$.

## Proof Architecture

- `Erdos706/Defs.lean`: Standalone definition of `SimpleGraph.DistancePlaneGraph`.
- `Erdos706/Ws38/*`: Algebraic plane $(E_{\mathrm{alg}}, K_{\mathrm{alg}})$, compact dual $D$, 1D Bochner theorem, line integration, measurable center, compact towers, relative singularity, conditional multiplicative averages, number-field unit-direction bases, Haar rigidity, spectral transfer, and bridge to Erdős 706.
- `Erdos706/Ws38Cert.lean`: Elementary Bessel $J_0$ certificate estimates and asymptotic closing lemma.
- `Solution.lean`: Proves `Erdos706.erdos_706` matching `Challenge.lean` definitionally with zero `sorry` and standard axioms only.

## Build & Verify

Toolchain: `leanprover/lean4:v4.35.0-rc2`.

```bash
lake build Challenge
lake --wfail build Erdos706 Solution
./scripts/verify-comparator.sh
```

Packaged for submission to [Palomar Registry](https://submit.palomar-registry.org/).
