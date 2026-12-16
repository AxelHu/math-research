<!-- 140 additive -->
# Degree bands for curves on prime Fermat surfaces

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PrimeFermat.lean) · [Audit](Audit.lean) · [Finite certificate](certificate)

For every prime p ≥ 5 consider the surface X₁ᵖ + X₂ᵖ + X₃ᵖ + X₄ᵖ = 0. The paper proves the following for geometrically integral curves defined over the rationals.

* The least degree of a nonplanar curve is **2p−2**. At equality the only classes are residual to two paired lines on a quadric, or for p = 5 also to a conic on a quadric.
* Below (p−1)(√p−4), the nonplanar curves belong to two explicit families. The possible degrees in this range are exactly the integers in the bands [e(p−1), ep] for e ≥ 2. Curves outside both families appear at degree p^(3/2) + O(p^(5/4)); the leading constant of the classification threshold is sharp.
* Of planar curves of geometric genus at most one, only the three paired lines and, on the quintic, one conic without real points occur. A separate finite computation shows that nonplanar curves on the quintic through degree 44 have **arithmetic genus** at least five. This does not exclude singular curves of smaller geometric genus.

**Conditional counting consequence.** If rational points on this one surface are not Zariski dense, there are Oₚ(B^(1/(p−1))) primitive nontrivial equal sums of two pth powers of positive roots at most B. The geometric theorems do not assume non-density. In particular this is not a proof of nonexistence of solutions to the fifth-power equation.

## Verification

**Selected parts, not end-to-end.** Lean checks numerical consequences of the line contacts, the determinant cutoff, the construction of two short rows, quintic factorizations and several numerical steps of the certificate. The geometric deductions, counting application and reduction of the finite search are paper proofs.

From the repository root with the pinned Mathlib cache:

~~~sh
lake build PrimeFermat
lake env leanchecker --fresh PrimeFermat
lake env lean -t0 -DwarningAsError=true papers/prime-fermat/Audit.lean
~~~

A separate integer C++17 checker reconstructs the quintic contact lattice from the witnesses, enumerates the classes and verifies the exclusions. It needs no external library. Allow tens of minutes on one core; the last few degrees account for most of the work.

~~~sh
cd papers/prime-fermat/certificate
c++ -O3 -std=c++17 check.cpp -o /tmp/prime-fermat-check
/tmp/prime-fermat-check
~~~

Successful output ends in `Verified: 8866 classes in the second range.` The sharp gap, plane curves, band classification and asymptotic sharpness do not use this computation. Only the arithmetic-genus bound and the quintic part of the equality classification use it.
