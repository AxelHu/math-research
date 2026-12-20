<!-- 248 geometry -->
# Early saturation in a three-map self-similar set

Preprint #248 continues the first-level analysis of [Preprint #234](../no-single-window/README.md). The [manuscript](paper.tex) and [PDF](paper.pdf) use the same three-map set. Its digits must satisfy `a + c ≤ 1` at every position.

For any fixed loss of terminal entropy, Theorem 1 realizes almost all final bits under common, exact scalar observations within `O(2^j / (log j)^β)` rows, where `β = log₆(96/67)`. The two-row update returns the helpers to zero and keeps a selected data bit distinct during all subsequent opportunities. Corollary 2 identifies a range of widths at which the prescribed and upper dimensions both equal `log_B 5`. Theorem 9 reduces the two-endpoint question to comparisons of finite first hitting times. The paper leaves that comparison undecided.

## Verification in Lean

The [reader statements](Statement.lean) and [axiom audit](Audit.lean) import [EarlySaturation](../../formal/EarlySaturation.lean).

| Module | Checked claims |
| --- | --- |
| [Cells](../../formal/EarlySaturation/Cells.lean) | The K₄ edge counts, the residue certificate and the two coefficient bounds for arbitrary products of cells |
| [Selectors](../../formal/EarlySaturation/Selectors.lean) | The forward rank shift, selector overlaps and equality of selector sums |
| [Pulses](../../formal/EarlySaturation/Pulses.lean) | Both update rows, the forbidden-letter constraint, retention of a stored bit and the rule for helpers |
| [Weights](../../formal/EarlySaturation/Weights.lean) | The scalar identity for a finite convolution, assuming all its nonzero contributions fit in the row |
| [Visible](../../formal/EarlySaturation/Visible.lean) | A counting injection proving the visible-row lower bound for any terminal family |

The random allocation, probability estimates, global scheduling argument, Hamming count, asymptotic claims and geometric comparison are paper proofs. The geometric argument uses the cylinder estimate from Section 2 of Preprint #234.

## Reproduction

With the library registered in the main repository, run the following from its root with Lean and Mathlib v4.29.0.

```sh
lake build EarlySaturation
lake env lean -t0 -DwarningAsError=true papers/early-saturation/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/early-saturation/Audit.lean
lake env leanchecker -v EarlySaturation
lake env leanchecker -v --fresh EarlySaturation
python3 -B papers/early-saturation/checks/pulses.py
```

The [finite experiment](checks/pulses.py) uses Python 3.10 or later and only the standard library. It checks the first two tensor powers, the selector and rank calculations, and exact integer observations for 160 histories including repeated helper use and skipped offers at occupied data sites. These small tests do not extrapolate the asymptotic estimates.

To typeset the paper, run `pdflatex -halt-on-error paper.tex` twice in this directory.
