<!-- 211 combinatorics -->
# Optimality regions and uniform margins for weighted chains

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/TangentChains.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a finite measure on a partially ordered set, the deficit of a finite chain is the difference between the supremal chain weight and its own weight. This paper studies three properties of families of such measures. The supremum may admit a finite formula, every winning chain may have all its positive points in one common finite set, or a uniform margin may control all changes outside a common finite set.

A single limiting obstruction detects failure of the margin in finite-dimensional families. For closed parameter cones, iterated optimization on tangent cones gives a test of sharp depth $d-1$ in dimension $d\ge3$. Under individual positive gaps, two other tests distinguish finiteness of the formula from finiteness of the union of all optimal positive cores.

For linear models with a formula of at most $m$ terms, domination and stability give exact criteria for the margin and for coverage of all cores. Theorem 8.7 tests both criteria on the same normalized sections. At a failure whose zero set spans $z$ dimensions, at most $d-z-1$ terms suffice. The universal bound $d-2$ is sharp even with just one nonsmooth ray. Proposition 9.3 gives examples using $d-1$ second-order cone constraints.

## Verification

The library uses [ChainOptima](../../formal/ChainOptima.lean). A formula for the minimum mass outside a chain gives the corresponding maximum formula for the mass on the chain by subtracting from the total mass.

- [CoreSize](../../formal/TangentChains/CoreSize.lean), [LawSize](../../formal/TangentChains/LawSize.lean) and [Branches](../../formal/TangentChains/Branches.lean) prove the bounded-size criterion in Corollary 2.2, the measure version and the infinite-subsequence obstruction.
- [UniversalMargins](../../formal/TangentChains/UniversalMargins.lean) and [Universal](../../formal/TangentChains/Universal.lean) prove the model equivalences in Theorems 7.1 and 8.1. The countermodels are injective families of finite measures on one countable order. [MeasureMargin](../../formal/TangentChains/MeasureMargin.lean) proves the deficit comparison in Proposition 8.2.
- For closed pointed cones, including cones of non-full span, [Sublist](../../formal/TangentChains/Sublist.lean), [ContactReduction](../../formal/TangentChains/ContactReduction.lean), [StableSublist](../../formal/TangentChains/StableSublist.lean) and [SharpDimension](../../formal/TangentChains/SharpDimension.lean) prove the support selection and dimension bounds. [ClosedContacts](../../formal/TangentChains/ClosedContacts.lean) and [BoundedContacts](../../formal/TangentChains/BoundedContacts.lean) prove the two section tests.
- [SharpTest](../../formal/TangentChains/SharpTest.lean), [SharpExample](../../formal/TangentChains/SharpExample.lean) and [SharpMargins](../../formal/TangentChains/SharpMargins.lean) give the exact thresholds and minimum formula sizes in Theorem 9.1 via the alternative construction of Proposition 9.3. [ExceptionalRay](../../formal/TangentChains/ExceptionalRay.lean) identifies the exceptional ray, and [Auxiliary](../../formal/TangentChains/Auxiliary.lean) proves the reduced lift and its coordinate count.

The full residual criterion, the optimality-region and iterated tangent arguments, the unrestricted radial criterion, the first construction in Section 9 and the illustrations in Section 10 remain manuscript proofs here. The audit checks the declarations imported by this library and their recursive axiom dependencies.

~~~sh
lake build TangentChains
lake env lean -t0 -DwarningAsError=true papers/tangent-chains/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/tangent-chains/Audit.lean
lake env leanchecker -v TangentChains
lake env leanchecker --fresh -v TangentChains
~~~
