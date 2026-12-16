<!-- 136 additive -->
# Prime switching and a counting form of Vojta's inequality on surfaces

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PrimeSwitching.lean) · [Audit](Audit.lean)

The rational-point case of truncated Vojta in all dimensions gives a counting inequality for every smooth projective surface over a number field, with reduced strict normal crossings boundary. The proof uses prime switching, corrected logarithmic tangent lattices, weak toroidalization and the normal evaluation determinant. It does not use the independent all-dimensional draft cited in the paper.

Some consequences with the same dependence:

* On a fixed smooth cubic surface over the base field, the number of rational points off its lines of relative height at most B is O(B^(1+ε)). No leading constant or sharp logarithm is claimed.
* A single infinite set of prime roots has x^(1−o(1)) members in every [x,2x], and its cubes form a Sidon set. The same roots can handle all powers at least three simultaneously. This gives the full exponent, not positive density in [Erdős problem 1206](https://www.erdosproblems.com/1206), and is not a solution to problem 39.
* For **all powers at least four** one common set of roots of positive natural density works. One can also keep almost all primes, losing only O(B^(2/3+ε)) primes up to B. The proof bounds primitive collisions, then removes all multiples of their largest roots. For each fixed d≥4 the number of nontrivial ordered positive collisions with roots at most B is c_d B + O(B^(2/3+ε)), with c₄>0.

**Scope.** Paper proof, with the Diophantine input identified as [OpenAI, Theorem A](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf).

## Verification

**Selected results, not an end-to-end proof.** Lean checks the parameter inequality and the complete numerical descent of Sections 4–5 **given** the geometric switching inequalities. It also checks the conic degree obstruction, the quartic and quintic factorizations, and anisotropy of both lifted conics. The [finite-field enumeration](../../tools/check_power_conics.py) is separate, reproducible Python using only the standard library. The geometry, arithmetic inputs and counting theorems are manuscript arguments.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build PrimeSwitching
lake env leanchecker --fresh PrimeSwitching
lake env lean -t0 -DwarningAsError=true papers/prime-switching/Audit.lean
python3 tools/check_power_conics.py
~~~
