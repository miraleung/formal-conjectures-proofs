# Erdős Problem 820 — Power-of-Two Upper Bound Variant

Lean 4 formalization proving `Erdos820.erdos_820.variants.two_pow_upper` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/820.lean`).

## Theorem

Let $K(n)$ be the smallest integer $k \ge 2$ such that $\gcd(k^n - 1, 2^n - 1) = 1$. The compared
theorem `Erdos820.erdos_820.variants.two_pow_upper` establishes that there exists an unspecified
positive constant $c > 0$ such that for every $\varepsilon > 0$ and all sufficiently large $n$,

$$K(n) < \exp\!\left(n^{(c + \varepsilon) / \log\log n}\right).$$

## Proof Idea

By analyzing prime divisors of $2^n - 1$ through multiplicative orders and applying a sieve /
Chebyshev-style estimate, the internal proof shows $K(n) \le \exp(50 \, \tau(n) (\log n)^2)$ for all
$n \ge 16$, where $\tau(n)$ is the divisor function. Combining this with an explicit Wigert-type
asymptotic bound $\tau(n) \le \exp((\log 2 + \delta) \log n / \log\log n)$ witnesses the existential
constant $c > 0$ in `Erdos820.erdos_820.variants.two_pow_upper` (note that the compared `Challenge`
statement asserts only `∃ c > 0`, not a specific numerical value of `c`).

## Repository Layout

- `Challenge.lean` — statement-only surface declaring `Erdos820.K` and
  `Erdos820.erdos_820.variants.two_pow_upper`.
- `Solution.lean` — connects `Erdos820.erdos_820.variants.two_pow_upper` to `Erdos820TwoPowUpper`.
- `Erdos820TwoPowUpper/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos820TwoPowUpper/Proof.lean` — sieve, divisor asymptotic, and final bound (`erdos_820_two_pow_upper_proof`).
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and verification script.
- `formalization.yaml` — Palomar v0.4 metadata record.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build
./scripts/verify-comparator.sh
```

To register a pinned commit on Palomar, submit the repository and full 40-character commit SHA at
https://palomar-registry.org/.

## Literature Search & Provenance

- **Problem statement:** P. Erdős (1974), *Remarks on some problems in number theory*; `erdosproblems.com/820`.
- **Classical bound adapted:** S. Wigert (1907), *Sur l'ordre de grandeur du nombre des diviseurs d'un entier*, combined with multiplicative-order prime-divisor sieve estimates.
- **Prior formalization:** An independent July 2026 Lean 4 formalization was posted on [`erdosproblems.com/forum/thread/820#post-7756`](https://www.erdosproblems.com/forum/thread/820#post-7756) (`proof-claim:2e58a1390acd4e6b89490b881ad2c77a#post-7756`).
- **Novelty:** Unknown — no exhaustive search of the analytic number theory literature was performed; no first-presentation or priority claim is made.

## License

Licensed under the [Apache License 2.0](../LICENSE).

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-820-two-pow-upper/comparator.json`.
