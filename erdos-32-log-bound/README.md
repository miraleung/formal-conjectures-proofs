# Disproof of the O(log N) Additive Complement Bound for Primes (Erdős Problem 32 Variant)

Standalone Lean 4 / Mathlib (`v4.35.0-rc2`) disproof of `Erdos32.erdos_32.variants.log_bound`, matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/32.lean) (negated for disproof).

## Theorem

There is no subset $A \subseteq \mathbb{N}$ that is an additive complement to the primes (every sufficiently large integer is $p + a$ with $p$ prime and $a \in A$) while satisfying $|A \cap \{1, \dots, N\}| = O(\log N)$. The proof formalizes Artyom Radomskii's elementary sieve and large-shift argument from scratch using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- Artyom Radomskii, *A lower bound for additive complements to the primes*, [arXiv:2610.14127](https://arxiv.org/abs/2610.14127) (2026).
- Paul Erdős, *Some results on additive number theory*, Proc. Amer. Math. Soc. 5 (1954), 847–853.
- Imre Z. Ruzsa, *On the additive completion of primes*, Acta Arith. 86 (1998), 269–275.
- Richard K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer (2004).
- Thomas Bloom, [Erdős Problem #32](https://www.erdosproblems.com/32).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build Erdos32LogBound Solution
./scripts/verify-comparator.sh
```

Packaged for submission to the [Palomar Registry](https://palomar-registry.org/) via `comparator.json`.

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-32-log-bound/comparator.json`.
