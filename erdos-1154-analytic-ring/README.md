# Edgar–Miller Theorem for Analytic Subrings of ℝ (Erdős Problem 1154)

Complete, sorry-free Lean 4 proof of `Erdos1154.erdos_1154.variants.analytic_ring`
from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1154.lean):

> If a subring $R \le \mathbb{R}$ is an analytic set, then either $R = \mathbb{R}$ or $\dim_H(R) = 0$
> (G. A. Edgar and C. Miller, *Borel subrings of the reals*, Proc. Amer. Math. Soc. 131 (2003), 1121–1129).

## Build & Verify

- **Lean toolchain:** `leanprover/lean4:v4.35.0-rc2`
- **Build command:** `lake build`
- **Permitted axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **Palomar Registry submission:** <https://submit.palomar-registry.org/>
