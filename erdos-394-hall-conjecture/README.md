# Erdős Problem 394 (Erdős-Hall Conjecture Disproof)

Unconditional Lean 4 disproof of `Erdos394.erdos_394.variants.hall_conjecture` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/394.lean), proving that the conjecture $\sum_{n \le x} t_2(n) = o(x^2 / (\log x)^c)$ for all $c < \log 2$ fails at $c = 2/3 < \log 2$.

## Verification

```bash
lake build Challenge
lake --wfail build Erdos394 Solution
./scripts/verify-comparator.sh
```
