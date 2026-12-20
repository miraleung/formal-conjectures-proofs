# Negative Resolution of the D-space Problem for Regular Lindelöf Spaces

Formal Lean 4 disproof in ZFC of `OpenProblemsInTopologyII.Chapter13.problem_336`
from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Books/OpenProblemsInTopologyII/Chapter13.lean):

> **Question 1 (Problem 336).** Is every regular ($T_3$) Lindelöf space a $D$-space?
> **Answer:** No (disproved in ZFC, formalizing B. Tsaban, *A solution of the D-space Problem*, [arXiv:2609.08039](https://arxiv.org/abs/2609.08039) v4, §§2–3).

## Build & Verify

- **Lean toolchain:** `leanprover/lean4:v4.35.0-rc2`
- **Build command:** `lake build`
- **Permitted axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **Palomar Registry submission:** <https://submit.palomar-registry.org/>
