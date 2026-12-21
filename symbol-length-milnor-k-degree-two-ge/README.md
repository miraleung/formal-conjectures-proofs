# Degree-2 Symbol Length Lower Bound for $K^M_2(\mathbb{C}(x_1, \dots, x_m))/p$

Complete, sorry-free Lean 4 proof of
`SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two_ge` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/SymbolLengthMilnorKTheory.lean):

> For every $m \ge 1$ and prime $p$, every symbol-length bound $k$ of
> $K^M_2(\mathbb{C}(x_1, \dots, x_m))/p$ satisfies $m - 1 \le k$
> (K. J. Becher and D. W. Hoffmann, *Symbol lengths in Milnor $K$-theory*,
> Homology Homotopy Appl. 6 (2004), no. 1, 17–31, Proposition 4.5).

The proof constructs a direct ring homomorphism from $K^M_*(\mathbb{C}(t, y_1, \dots, y_r))/p$
($r = m - 1$) into a truncated degree-2 ring over $\mathbb{Z}/p\mathbb{Z}$ using lexicographic
multi-degrees in $(y_1, \dots, y_r)$ and leading-coefficient root multiplicities in $\mathbb{C}[t]$,
verifies the Steinberg relation via a four-way lexicographic leading-term trichotomy, and bounds
the number of symbols via the rank of an invertible $2r \times 2r$ block-skew matrix over
$\mathbb{Z}/p\mathbb{Z}$.

## Build & Verify

- **Lean toolchain:** `leanprover/lean4:v4.35.0-rc2`
- **Build command:** `lake build`
- **Permitted axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **Palomar Registry submission:** <https://submit.palomar-registry.org/>
