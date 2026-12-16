<!-- 142 additive -->
# The low-degree curves on a Fermat sextic and equal sums of higher powers

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SexticContacts.lean) · [Audit](Audit.lean) · [Exact certificate](certificate)

On the surface x⁶ + y⁶ = u⁶ + v⁶ there are exactly **72 geometrically integral nonplanar curves defined over the rationals of degree at most seven**. All are smooth. Their seven symmetry orbits consist of 16 genus-one curves, 24 genus-three curves and 32 genus-six curves. Half the genus-one curves have no real point and the others have no 3-adic point. The paper also excludes nontrivial rational points on all 24 genus-three curves.

**Arithmetic consequence, with an external input.** Assuming the rational-point case of truncated Vojta for curves and surfaces, the total number of primitive nontrivial equal sums of two nth powers with positive roots at most B, summed over all n ≥ 5, is O(B^(1/4)). The geometric classification does not use this input. For a fixed exponent the counting argument needs only non-density on the corresponding surface. We do not assert that no nontrivial equal sums exist.

This uses the [prime-degree classification](../prime-fermat) and the unbounded-exponent argument in [Prime switching](../prime-switching).

## Verification

**Selected parts, not end-to-end.** Lean checks the arithmetic reduction on the quadric B for all integer homogeneous coordinates (by a direct descent), the elliptic discriminant obstructions, and selected polynomial and numerical identities. The contact enumeration and section checks are a separate exact computation. The geometric and counting arguments are paper proofs.

From the repository root with the pinned Mathlib cache:

~~~sh
lake build SexticContacts
lake env leanchecker --fresh SexticContacts
lake env lean -t0 -DwarningAsError=true papers/sextic-contacts/Audit.lean
~~~

The Python checker uses SymPy (tested with 1.14) and requires assertions enabled. It reconstructs the line lattice, verifies the supplied degree-zero basis, exhausts the integral norm budgets and checks the witnesses for the surviving classes.

~~~sh
python3 papers/sextic-contacts/certificate/check.py
~~~

Expected counts by degree 2 through 7 are 0, 0, 0, 0, 6, 9 before the final exclusions and orbit expansion. The last line is `All sextic checks passed.`
