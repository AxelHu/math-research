<!-- 205 probability -->
# Rare gates and entropy transitions on very large Boolean blocks

AxelHu, with Codex · Preprint 205 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/RareGates.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a block of independent biased bits, take the meet or the join of two independent samples at each step. The choice is shared by all coordinates. Close to the reciprocal of the all-meet probability, two types of local changes determine the high-order Rényi entropies to an additive error tending to zero. The critical formula distinguishes the logarithmic leading order from the finer loss when the maximizing phase is unattainable. The latter uses $V=v\log m+\rho_0+o(1)$.

The phase derivative estimate is uniform in phase for a fixed bias, exponent and derivative order. It gives no rate for the entropy remainder. For restricted tree models the weight at each cost counts only the allowed labellings.

## Lean coverage

[Lean source](../../formal/RareGates.lean) · [Statement and checks](Statement.lean) · [Theorem dependencies](Audit.lean)

The module `RareGates` proves Lemma 10.2 and the common-factor reduction in the proof of Theorem 10.1. The short statement file repeats the modulus test and the rational polynomial conclusion with their formulas expanded.

* `gate_energy_gt` and `power_envelope` prove opposite bounds on the sum of the squared moduli in the open punctured unit disk. The former derives its real coordinates from the complex argument and proves the polynomial certificate for strict positivity. The latter uses the sum of the exponents and a sixth-root tangent inequality.
* `no_inside_gate` rules out simultaneous solutions of the two modulus equations. For the actual polynomials U and V, `common_root_norm_ge` derives both gate identities and excludes every common root of modulus below one.
* `complex_factor_dvd` uses the product of the roots and the derivative at a unit root to control multiplicities. `monic_factor_dvd` derives the needed constant term using the monic integral polynomial U. Finally `gate_gcd_dvd` proves over the rationals that the gcd divides $X^{2h}-1$, for natural numbers satisfying $3h<4i$, $i<h$, $h<3j$ and $j<h$.

The proof starts at these exponent bounds. The estimates deriving the bounds from a putative near resonance, the subsequent Bézout coefficient estimates, the final separation constant, and the probabilistic and entropy results remain manuscript proofs.

## Verification

The script uses Python and mpmath 1.3.0. It uses exact integers and fractions for tree enumeration, transforms and polynomial identities. The saddle and Fourier comparisons are numerical illustrations.

Finite checks and reference outputs

* [rare gates](../../tools/check_rare_gates.py) · [reference output](rare_gates_expected.txt)

From the repository root with the pinned toolchain, run

~~~sh
lake build RareGates
lake env lean -j1 -DwarningAsError=true papers/rare-gates/Statement.lean
lake env lean -j1 -DwarningAsError=true papers/rare-gates/Audit.lean
lake env leanchecker -v RareGates
python3 -B tools/check_rare_gates.py | cmp - papers/rare-gates/rare_gates_expected.txt
cd papers/rare-gates
for pass in 1 2 3; do pdflatex -halt-on-error paper.tex; done
~~~
