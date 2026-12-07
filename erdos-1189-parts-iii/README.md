# Erdős Problem 1189, Part (iii)

Unconditional Lean 4 proof of `Erdos1189.erdos_1189.parts.iii` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1189.lean), proving that the maximum reciprocal sum $\max \sum_{m \in M} 1/m$ over irreducible covering sets $M$ of size $k$ satisfies `maxReciprocalSum =Θ[atTop] (fun k => Real.log k)`.

## Verification

```bash
lake build Challenge
lake --wfail build Erdos1189 Solution
./scripts/verify-comparator.sh
```

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-1189-parts-iii/comparator.json`.
