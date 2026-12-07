# Existence of an Elliptic Curve over $\mathbb{Q}$ of Rank at Least 32

Standalone Lean 4 / Mathlib (`v4.35.0-rc2`) proof of `EllipticCurveRank.RatEllipticCurve.exists_rank_ge_thirtytwo`, matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/EllipticCurveRank.lean) verbatim.

## Theorem

There exists a reduced short Weierstrass elliptic curve $E : y^2 = x^3 + A x + B$ over $\mathbb{Q}$ (`RatEllipticCurve`) whose Mordell–Weil rank (`Module.finrank ℤ E.toWeierstrass.Point`) is at least $32$.

The proof is completely self-contained over Mathlib (zero external Lean dependencies, zero `sorry`, zero `native_decide`):

1. **Curve & 32 Independent Points (`EllipticCurveRank32/Curve.lean`)**: Constructs the reduced integral short Weierstrass model of [ICARM curve #4239](https://elliptic-rank.icarm.cloud/curve/4239) (Noam D. Elkies, Zev Klagsbrun, and Samuel Li), proves its reducedness ($\gcd(A, B) = 81675 = 3^3 \cdot 5^2 \cdot 11^2$), non-vanishing discriminant, and irreducibility of $X^3 + A X + B$ over $\mathbb{Q}$ (mod $7$), and certifies $\mathbb{Z}$-linear independence of 32 explicit integral points via 32 unramified $p$-adic $2$-descent homomorphisms and an explicit $32 \times 32$ inverse matrix over $\mathbb{F}_2$.
2. **Mordell's Theorem (`EllipticCurveRank32/Mordell.lean`)**: Proves `Module.Finite ℤ E.Point` for any short Weierstrass curve over $\mathbb{Q}$ with $4 A^3 + 27 B^2 \neq 0$ and irreducible cubic via integral coordinate normalization, cubic-field $2$-descent with $\ker \delta = 2 E(\mathbb{Q})$, ideal squarefree factorization in $\mathcal{O}_K$ + finiteness of $\mathrm{Cl}(\mathcal{O}_K)$ + Dirichlet's unit theorem, and elementary naive height descent using exact homogeneous degree-$3$ resultant identities.

## References

- Noam D. Elkies, Zev Klagsbrun, and Samuel Li, [ICARM Elliptic Curve Rank Leaderboard — curve #4239](https://elliptic-rank.icarm.cloud/curve/4239) (submitted 2026-10-15).
- Wikipedia, [Rank of an elliptic curve](https://en.wikipedia.org/wiki/Rank_of_an_elliptic_curve).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build EllipticCurveRank32 Solution
./scripts/verify-comparator.sh
```

Packaged for submission to the [Palomar Registry](https://palomar-registry.org/) via `comparator.json`.

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `elliptic-curve-rank-32/comparator.json`.
