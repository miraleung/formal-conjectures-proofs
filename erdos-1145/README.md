# Erdős Problem 1145 (Disproof)

Lean 4 formalization proving `Erdos1145.erdos_1145` (disproof) from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/1145.lean`).

## Theorem

Disproves the Erdős–Sárközy conjecture (`Erdos1145.Erdos1145Prop`): there exist infinite sets
$A, B \subset \mathbb{N}$ with $a_n / b_n \to 1$ such that $A + B$ contains all sufficiently
large integers, yet $\limsup_{{n \to \infty}} (1_A * 1_B)(n) < \infty$.

## Proof Idea

Following Howe, Huffman, Kohlmeyer, and Kruer (2026), we construct $A$ and $B$ inductively in
dyadic scales with controlled residue counts modulo powers of $2$, pairing elements block-by-block
so that $|a_i - b_i|^2 \le 25 b_i$ (implying $a_i / b_i \to 1$), every $n \ge 16384$ lies in
$A + B$, and every $n$ has at most $47005$ representations in $A + B$.

## Repository Layout

- `Challenge.lean` — statement-only surface inlining `Set.indicatorOne` and
  `AdditiveCombinatorics.sumConv`, declaring `Erdos1145.Erdos1145Prop` and `Erdos1145.erdos_1145`.
- `Solution.lean` — connects `Erdos1145.erdos_1145` to `Erdos1145`.
- `Erdos1145/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos1145/Proof.lean` — dyadic construction, pairing asymptotics, and representation bound (`erdos_1145_proof`).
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
