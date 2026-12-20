# Limit records and stationary laws on rotating slices

[Paper](paper.pdf) · [TeX](paper.tex) · [Reader statements](Statement.lean) · [Axiom audit](Audit.lean) · [Lean entry](../../../../formal/SliceOscillations/Paths.lean)

This supplement to [Preprint 194](../../paper.pdf) keeps **all**
future coordinates of a late shift. Its main inputs are the
[fixed-window theorem](../paper.pdf), [local control](../visits/paper.pdf)
and [strict continuous upper bounds](../extrema/paper.pdf). Distinct
words at a projected overlap contribute separately.

## Phase fibres

Choose an angle outside a null set, then an offset outside a set
of zero length in the projection. Multiply each level count by
$(125/169)^n$ and divide by the projected density. A state records
the current direction and an entire future sequence of values.
Use the product topology. The set $X$ of limits of translates whose
starting index tends to infinity is compact and the shift maps it
onto itself.

At a phase $z$, every limiting record lies between the zero record
and the angular projection-length record, coordinate by coordinate.
The former always belongs to $X$. The latter is in $X$ and differs
from the former at Haar almost every phase. On a residual set of
phases the zero record is the whole fibre.

For any fixed phase and any target phase, one sequence of times takes
the whole fibre to the target zero record. Proximal pairs are exactly
the pairs with equal phase. The zero section is the unique minimal
set. Every continuous observation whose distances are preserved by
the shift factors continuously and uniquely through the phase.

## Stationary laws

The two endpoint laws are the images of uniform angular measure by the
two sections. Both are invariant and ergodic. They are mutually singular,
although every invariant probability supported on $X$ has the zero
section in its support.

An increasing Borel functional can depend on the direction and infinitely
many record coordinates. If it is integrable under both endpoint laws,
then it is integrable under any stationary law and its mean lies between
the endpoint means. Strict increase whenever one fixed coordinate
increases along comparable records makes both optimizers unique.
In particular the current coordinate has unique maximizing and minimizing
laws. [Stationary scales](../scalars/README.md) restricts all ergodic
laws to scaled graph laws. The existence of intermediate scales remains open.

## Lean verification

The [modules](../../../../formal/SliceOscillations/Paths) prove all three
numbered theorems and the three limits in equation (3). The reader file
uses a sequential definition of the limit space.

| Modules | Purpose |
| --- | --- |
| `Tracks`, `Limits`, `Order`, `Backward` | Finite and infinite records, compactness, order bounds, surjectivity |
| `Dark`, `Fibres`, `Minimal`, `Factor` | Simultaneous collapse, unique minimal set, continuous factors |
| `GraphLaw`, `Separation` | Almost-everywhere inclusion of the angular graph and its separation from zero |
| `Stationary`, `Marginal`, `Support`, `Endpoints` | Invariant laws, angular marginal, support, ergodicity and singularity |
| `Score`, `Unique`, `Comparison`, `Strictness`, `Main` | Sharp mean bounds and extremal measures for entire records |

From the repository root run

```sh
lake build +SliceOscillations.Paths
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/paths/Statement.lean
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/paths/Audit.lean
lake env leanchecker -v SliceOscillations.Paths.Tracks \
  SliceOscillations.Paths.Limits \
  SliceOscillations.Paths.Order \
  SliceOscillations.Paths.Dark \
  SliceOscillations.Paths.GraphLaw \
  SliceOscillations.Paths.Fibres \
  SliceOscillations.Paths.Minimal \
  SliceOscillations.Paths.Stationary \
  SliceOscillations.Paths.Marginal \
  SliceOscillations.Paths.Support \
  SliceOscillations.Paths.Score \
  SliceOscillations.Paths.Unique \
  SliceOscillations.Paths.Backward \
  SliceOscillations.Paths.Endpoints \
  SliceOscillations.Paths.Separation \
  SliceOscillations.Paths.Comparison \
  SliceOscillations.Paths.Strictness \
  SliceOscillations.Paths.Factor \
  SliceOscillations.Paths.Main \
  SliceOscillations.Paths
```

The replay selects all 20 new modules. The audit examines 169 declarations
including 136 proof constants. The reader file has ten independently
checked statements, including equivalence of the two definitions of $X$.
