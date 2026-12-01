# Erdős Problem 676

Lean 4 formalization disproving `Erdos676.erdos_676` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/676.lean`).

## Theorem

It is false that every sufficiently large integer $n$ can be written as $n = a p^2 + b$
with $p$ prime, $a \ge 1$, and $0 \le b < p$; infinitely many exceptions exist.

## Proof Idea

Following Howe, Huffman, Kohlmeyer, and Kruer (arXiv:2611.00750), we combine:
- Chebyshev/Mertens prime sums and Fourier-analytic avoidance of large primes $p > z$,
- Chinese Remainder Theorem residue-class counting and first-moment estimates,
- A uniform two-position Selberg sieve and second-moment variance bound over short intervals,
showing that every sufficiently large interval $[X+1, 2X]$ contains an exceptional integer.

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring `Erdos676.erdos_676`.
- `Solution.lean` — connects `Erdos676.erdos_676` to `Erdos676.erdos_676_proof`.
- `Erdos676/ChebyshevFourier.lean` — Chebyshev/Mertens bounds and Fourier large-prime avoidance.
- `Erdos676/SieveFirstMoment.lean` — CRT counting, product weights, first moment, and Selberg sieve.
- `Erdos676/SecondMoment.lean` — local mean averaging, second moment, and infinitely many exceptions.
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and check.
- `formalization.yaml` — Palomar v0.4 metadata record.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build
./scripts/verify-comparator.sh
```

To register a pinned commit on Palomar, submit the repository and full 40-character commit SHA at
https://submit.palomar-registry.org/.

## License

Licensed under the Apache License 2.0 (see the repository-root `LICENSE`).
