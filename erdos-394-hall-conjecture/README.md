# Erdős Problem 394 (Erdős-Hall Conjecture Disproof)

Unconditional Lean 4 disproof of `Erdos394.erdos_394.variants.hall_conjecture` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/394.lean). The exported `Challenge.lean` theorem establishes the bare negation `¬ (∀ c < Real.log 2, (fun x ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, (t 2 n : ℝ)) =o[atTop] (fun x ↦ x ^ 2 / (Real.log x) ^ c))`; internally, `Erdos394/HallDisproof.lean` proves this by instantiating the constructive witness `c = 2/3 < Real.log 2`.

## Verification

```bash
lake build Challenge
lake --wfail build Erdos394 Solution
./scripts/verify-comparator.sh
```

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-394-hall-conjecture/comparator.json`.
