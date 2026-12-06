# Erdős Problem 664 — Disproof of the Block-Design Variant

Standalone Lean 4 / Mathlib (`v4.35.0-rc2`) disproof of the pairwise-balanced block-design variant of Erdős Problem 664 (`Erdos664.erdos_664.variants.block_design`), matching `google-deepmind/formal-conjectures` verbatim.

## Theorem

It is false that for every $c > 0$ there exists $K \in \mathbb{N}$ such that every pairwise balanced block design $A_1, \dots, A_m \subseteq \{1, \dots, n\}$ with $|A_i| > c\sqrt{n}$ admits a transversal $B \subseteq \{1, \dots, n\}$ satisfying $1 \le |B \cap A_i| \le K$ for all $i$.

In fact, this fails already at $c = 1/4$: for every $K \in \mathbb{N}$ and a sufficiently large prime $q$, a subset $R \subseteq \mathrm{PG}(2, q)$ induces a pairwise balanced block design where every block has size strictly greater than $(q+1)/4 > \frac{1}{4}\sqrt{|R|}$, yet no transversal of the induced design has intersection at most $K$ with every block.

## Reference

- Jiaxi Nie, *Block Designs with Large Transversal–Block Intersections* (`arXiv:2609.07736`, 2026).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build Erdos664 Solution
./scripts/verify-comparator.sh
```
