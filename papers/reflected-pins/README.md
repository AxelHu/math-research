<!-- 275 geometry -->
# Reflected scales in the pinned distance problem

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/ReflectedPins.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For independent source and pin measures on real Euclidean space of dimension $d\ge 3$, the paper proves absolute continuity of the distance measure at almost every pin when both lower dimensions exceed $5/3$ in dimension three, or $d/2+1/8$ in dimensions four, five and seven. In dimension six it suffices to have both lower dimensions at least $d/2+11/90$. From dimension eight on it suffices to have both at least $d/2+\min(1/9,16/(3d+32))$. These last two thresholds include equality. Section 1 derives the numbers from the square and linear estimates. One also gets a joint growth test for two unequal dimensions. The proof builds on the geometric and entropy argument of [Preprint 273](../irregular-pins/paper.pdf).

Two observers share a coarse incoming direction and a finite label for the pin. An unresolved location at one scale constrains the information used at pairs of depths reflected about that scale. A local addition inequality controls the mixing of adjacent rank levels. Charging deficits to an increasing function on the set of reflection centres yields the coefficient $3q/16$ with $q=\min(s,t,d-1)$ for the two dimension parameters $s,t$.

## Verification

The 98-module Lean 4.29.0 library ReflectedPins depends only on Mathlib. It formalizes the deterministic inequalities for reflected information arrays. The statement file identifies the main declarations and the audit checks every declaration of the library.

- Path.linear_barrier rules out paths with small relative error under the strict inequality $2s-d-1+(3q/16)(s+t-d)>0$ and $q>(d-1)/2$. Path.linear_explicit includes equality at the sufficient common bound $d/2+16/(3d+32)$.
- Path.rounded_barrier uses the integer rank levels. Path.combined_barrier takes the stronger of the rounded and linear tests. These bounds allow perturbations in the input exponents and are uniform in the finite path length.
- The proof of the linear coefficient runs on finite arrays. It derives the charge on prefixes from variation and reflected inequalities, then applies a one-sided maximal bound to two discrete measures. An exact rational lower sum proves the required numerical constant. Trace.linear_charge and Trace.combined_charge give the corresponding conclusions for cumulative profiles approached by the finite tests.

The passage from distance bands to such arrays, the measure-theoretic reflection coupling, the square estimate and its new numerical substitutions, and the separate joint growth criterion remain in the paper. In particular the Lean entry does not assert the full pinned distance theorem.

From the repository root, run

```sh
lake build ReflectedPins
lake env lean -t0 -DwarningAsError=true papers/reflected-pins/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/reflected-pins/Audit.lean
lake env leanchecker -v ReflectedPins
lake env leanchecker -v --fresh ReflectedPins
```

Run pdfLaTeX three times in the paper directory to resolve cross-references.
