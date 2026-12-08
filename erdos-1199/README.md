# Erdos Problem 1199 (Owings's Sumset Conjecture)

Standalone Lean 4 formal proof of **Erdos Problem 1199** (`Erdos1199.erdos_1199` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1199.lean)):

> For every 2-colouring $\chi : \mathbb{N} \to \mathrm{Fin}\,2$, there exists an infinite set $A \subseteq \mathbb{N}$ such that $A + A$ is monochromatic.

## Proof Overview

This is a clean-room Lean 4 formalization of the proof by Wen Huang, Zhengxing Lian, Song Shao, Huihui Xiao, Hui Xu, and Xiankun Zhang ([arXiv:2607.17333](https://arxiv.org/abs/2607.17333)):

1. **Infinite Ramsey's Theorem for Pairs**: Self-contained proof via iterated infinite fiber selection.
2. **Thick-Colour Owings Reduction**: Proves that if one colour is thick (contains arbitrarily long intervals), then an infinite $A$ with monochromatic $A + A$ exists.
3. **Ultrafilter Semigroup & Affine Shift Dynamics**: Constructs the Stone–Čech semigroup $(\beta\mathbb{N}^*, +)$ with the doubling homomorphism $D$, proves existence of an Ellis–Numakura idempotent via Zorn's lemma and compactness, establishes the key identity $(p + p) \cdot c = J((Dp) \cdot c)$ on the affine shift space $X = \{0, 1\}^{\mathbb{Z}_{>0} \times \mathbb{Z}}$, and derives a contradiction via a minimal subsystem $M$ with $M \cap J(M) = \emptyset$ and a clopen half-space producing a thick factor colouring.

## Structure

- `Challenge.lean` — Verbatim problem statement (`Erdos1199.erdos_1199`).
- `Erdos1199/Proof.lean` — Complete sorry-free proof (`Erdos1199Proof.erdos_1199_proof`).
- `Solution.lean` — Exported theorem `Erdos1199.erdos_1199` matching `Challenge.lean`.
- `comparator.json` — Palomar Comparator specification (standard axioms `propext`, `Quot.sound`, `Classical.choice` only).
- `formalization.yaml` — Palomar v0.4 metadata.

## Verification

```bash
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
bash scripts/verify-comparator.sh
```
