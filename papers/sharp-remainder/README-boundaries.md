# Sharp local stability at the one- and two-atom boundaries

[Supplement to Preprint 215](boundaries.pdf) · [TeX](boundaries.tex) · [Main article](paper.pdf) · [Lean statements](BoundaryStatement.lean) · [Audit](Audit.lean)

The distances measure how far an internal law on a rank-two lattice is from one atom or from two tied atoms. The optimization allows countably many atoms with an arbitrary diffuse complement. A particular finite lattice may admit fewer profiles.

At sufficiently small positive distance from one atom the lower endpoint is missing. At the two-atom boundary the exact minimum has tied leaders and a single further atom. At either boundary the exact maximum uses a diffuse tail. These conclusions concern the original quotient at each distance and hold on the mass intervals in Section 1.

Sections 3 and 5 determine the full interval of second variations at a given first variation. The first-order subtraction uses the current mass and profile. In the two-atom case the minimizing coordinate changes twice, with two equal tail atoms in the middle regime. A further switch occurs precisely above the unique mass in $(0.36186,0.36189)$. This last transition concerns the conditional second variation. It leaves the fixed-distance extremizers unchanged.

## Scope of the four additional Lean modules

| File | Proven statements |
| --- | --- |
| [MomentTransfer](../../formal/SharpRemainder/MomentTransfer.lean) | The strict pair constraint for a summable list and the strict mass decrease under a transfer preserving the constraint on the increasing branch. |
| [GapExit](../../formal/SharpRemainder/GapExit.lean) | The real recurrence, weight contraction and accumulated error bound, covering both the first exit and no exit. The local residual and coarse estimates are inputs. |
| [KnotBound](../../formal/SharpRemainder/KnotBound.lean) | Quantitative separation from the chord, the last-piece reduction and the reciprocal-knot bound for all real multiplicities at least one. |
| [PhaseChoice](../../formal/SharpRemainder/PhaseChoice.lean) | The two gap identities, the order of the switches, all three minimizing sets including ties, and the sign test for an additional interior switch. The scalar inequalities are inputs. |

Build and check from the repository root with the pinned Lean toolchain.

~~~sh
lake build SharpRemainder
lake env lean -j1 -t0 -DwarningAsError=true papers/sharp-remainder/BoundaryStatement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/sharp-remainder/Audit.lean
lake env leanchecker -v SharpRemainder
lake env leanchecker -v --fresh SharpRemainder
~~~

The analytic expansions, Cauchy estimates, optimization over moment profiles, connection to the concrete coefficients, and error estimates for the rational calculations are proved in the paper. The new modules share the main library and its audit. The original sharp lower bound retains its earlier scope.

## Exact checks

Run from this directory with Python 3.10 or later. Only the first two checks need SymPy.

~~~sh
python3 check_one_atom.py
python3 check_power_sums.py
python3 check_extrema.py
python3 check_double_margins.py
python3 check_boundary_switches.py
~~~

- [Elementary coefficients](check_one_atom.py) and [power sums](check_power_sums.py) verify the one-atom expansion by different calculations.
- [Finite profile comparisons](check_extrema.py) test 645 profiles. The proof for countable lists is in Section 3.
- [Scalar bounds](check_double_margins.py) verify the degree-18 fits for the fixed-distance comparisons.
- [Switch inequalities](check_boundary_switches.py) constructs the raw logarithmic model through mass degree 21 and shape weight three. It checks all ten cleared residuals without a mass cutoff, derives 25 bounds for values and derivatives and verifies the comparisons on 2,048 closed subintervals. The two signs bracketing the new transition are checked separately.

The arithmetic scripts and the Lean proofs run independently.
