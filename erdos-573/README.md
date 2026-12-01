# Erdős Problem 573 (Disproof)

Lean 4 formalization proving `Erdos573.erdos_573` (disproof) from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/573.lean`).

## Theorem

Disproves the Erdős–Simonovits asymptotic conjecture:

$$\mathrm{ex}(n; \{C_3, C_4\}) \not\sim (n/2)^{3/2}.$$

## Proof Idea

Following Lv–Lu–Fang (2022) and Howe–Huffman–Kohlmeyer–Kruer (2026), we construct an infinite
family of $\{C_3, C_4\}$-free graphs over $\mathbb{F}_{659^{h+1}}$ using a $47$-element
multiplier set in $\mathbb{F}_{659}^\times$ and a shared-root reciprocal-label partition. For
every $h \ge 1$, the resulting graph strictly exceeds $(25001 / 25000) (n / 2)^{3/2}$ edges,
refuting asymptotic equivalence.

## Repository Layout

- `Challenge.lean` — statement-only surface declaring `Erdos573.cycleExtremalNumber` and
  `Erdos573.erdos_573`.
- `Solution.lean` — connects `Erdos573.erdos_573` to `Erdos573`.
- `Erdos573/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos573/Proof.lean` — finite-field affine construction, $\{C_3, C_4\}$-freeness, and asymptotic
  gap (`erdos_573_proof`).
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
https://submit.palomar-registry.org/.

## License

Licensed under the [Apache License 2.0](../LICENSE).
