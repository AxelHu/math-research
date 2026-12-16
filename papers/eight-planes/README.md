<!-- 154 additive -->
# Eight planes and the reduction of the Fermat septic

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/EightPlanes.lean) · [Audit](Audit.lean)

Consider the degree-p Fermat surface at p, for any prime p ≥ 7. After separating out the mean of its four coordinates and rescaling that mean, the special fiber becomes a purely inseparable cover of a plane. On this special fiber we classify **all integral curves of geometric genus zero or one** over the algebraic closure. Apart from the three paired lines, these curves are exactly the scheme-theoretic inverse images of the nonpaired plane curves of the same genera, with degree multiplied by p.

At seven, the tangent map of a separably projected curve forces many branches over the singularities. Eight planes count the sixteen singularities off the zero section three times each. For larger primes we use a logarithmic Wronskian. The final sections give a factorization test for characteristic-zero curves and a first-order obstruction: a characteristic-zero rational curve on the degree-p Fermat surface cannot specialize to one integral curve of degree pm with multiplicity one for 2 ≤ m ≤ (p−1)/2. At seven this excludes degrees 14 and 21. Reducible or multiple specializations are not ruled out.

## Verification

The Lean library checks the incidence counts in characteristic seven, two noncollinearity tests, the branch and genus inequalities, the four-term cancellation in the rank-deficient case, and coefficient and order calculations in the lifting obstruction. It does not formalize the underlying surface geometry, Wronskian construction or mixed-characteristic specialization. From the repository root:

~~~sh
lake build EightPlanes
lake env lean -t0 -DwarningAsError=true papers/eight-planes/Audit.lean
lake env leanchecker --fresh EightPlanes
~~~
