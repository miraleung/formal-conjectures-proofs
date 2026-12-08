# Disproof of Lower Bound in OEIS A069004 Stronger Conjecture

Standalone Lean 4 / Mathlib (`v4.35.0-rc2`) disproof of `OeisA69004.conjecture2.variants.without_upper_bound`, matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/69004.lean) verbatim.

## Theorem

Disproves T. D. Noe's lower bound $5 a(n) \ge \pi(n)$ for all $n > 1$, where $a(n) = \sum_{s=1}^{n-1} [\text{Prime}(n^2 + s^2)]$, by constructing $n = 2^{5k} \prod_{p \in P} p$ for a finite set $P$ of primes $p \equiv 3 \pmod 4$ with $\prod_{p \in P} \frac{p}{p-1} > 10000$ and $k$ sufficiently large, using Chebyshev's lower bound on $\pi(n)$ and a Selberg upper-bound sieve on $n^2 + s^2$, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build Oeis69004Lower Solution
./scripts/verify-comparator.sh
```

Packaged for submission to the [Palomar Registry](https://palomar-registry.org/) via `comparator.json`.

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `oeis-69004-lower/comparator.json`.
