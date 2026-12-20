# Mientka–Weitzenkamp Theorem up to $2^{44}$ (Erdős Problem 1142)

Complete, sorry-free Lean 4 proof of `Erdos1142.erdos_1142.variants.mientka_weitzenkamp`
from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1142.lean):

> The only integers $2 < n \le 2^{44}$ such that $n - 2^k$ is prime for all $k \ge 1$ with
> $2^k < n$ are $4, 7, 15, 21, 45, 75, 105$
> (W. E. Mientka and R. C. Weitzenkamp, *On $f$-plentiful numbers*, J. Combin. Theory 7 (1969), 374–377).

## Build & Verify

- **Lean toolchain:** `leanprover/lean4:v4.35.0-rc2`
- **Build command:** `lake build`
- **Permitted axioms:** `propext`, `Classical.choice`, `Quot.sound` (no `native_decide`)
- **Palomar Registry submission:** <https://submit.palomar-registry.org/>
