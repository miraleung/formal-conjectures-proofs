# Erdős Problem 996 (Disproof)

Lean 4 formalization disproving `Erdos996.erdos_996` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/996.lean`).

## Theorem

There is **no** positive constant $C > 0$ such that for every $f \in L^2(\mathbb{R}/\mathbb{Z})$
and every lacunary sequence $(n_k)_{k \ge 0} \subset \mathbb{N}$, having symmetric Fourier partial
sums satisfy

$$\|f - f_k\|_2 = O\!\left(\frac{1}{(\log\log\log k)^C}\right)$$

implies that for almost every $x \in \mathbb{R}/\mathbb{Z}$,

$$\lim_{N \to \infty} \frac{1}{N} \sum_{k=0}^{N-1} f(n_k x) = \int_{\mathbb{R}/\mathbb{Z}} f(t)\,dt.$$

## Proof Idea

We construct an explicit counterexample $f \in L^2(\mathbb{R}/\mathbb{Z})$ (with $\int f = 0$)
as a convergent orthogonal/sparse series of dyadic spike blocks together with a lacunary sequence
`lacSeq` of powers of $2$ organized into super-exponentially separated stages:

1. **Dyadic digit independence**: dyadic spike events $2^v x \in [0, 2^{-d})$ on disjoint binary
   digit windows are independent under Haar measure on $\mathbb{R}/\mathbb{Z}$.
2. **Parseval Fourier-tail control**: explicit $L^2$ tail bounds on dilated dyadic spikes ensure
   $\|f - f_k\|_2 = O(1 / (\log\log\log k)^C)$ simultaneously for every $C > 0$.
3. **Almost-everywhere divergence**: central digit windows guarantee that almost every $x$ hits
   infinitely many good stages where the ergodic average along `lacSeq` exceeds a fixed positive
   threshold, while a full-measure lower floor prevents cancellation.

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring `IsLacunary`,
  `Erdos996.fourierPartial`, and `Erdos996.erdos_996`.
- `Solution.lean` — connects `Erdos996.erdos_996` to the complete disproof in `Erdos996`.
- `Erdos996/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos996/Proof.lean` — full counterexample construction, Parseval tail bounds, and a.e.
  divergence proof (`Erdos996.erdos_996_proof`).
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and
  verification script.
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

Licensed under the [Apache License 2.0](../LICENSE) (matching `google-deepmind/formal-conjectures`
and the Palomar template).
