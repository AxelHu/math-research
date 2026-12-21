<!-- 221 probability -->
# Identifying perturbations of equal atoms in rank-two meet and join dynamics

AxelHu, with Codex · Preprint 221 · [Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/AtomPerturbations.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a law near equal leading atoms, we recover the gaps and the tail from the logarithmic product correction. Section 8 gives a two-term test for three or more leaders. A mass tending to zero more slowly than the perturbation is sufficient. At any prescribed positive linear slope the counterexample chooses a path with that slope. It does not assert equality along every such path. Sections 11–12 treat factorial growth, oscillating coefficients and truncation on the reference laws.

## Lean coverage

The [Lean library](../../formal/AtomPerturbations.lean) proves that the power sums from any fixed positive order onward determine the positive entries of a summable tail with multiplicity. The total mass then determines its diffuse part. Newton's identities recover the finite gap multiset. The library gives the first distinct datum of two inequivalent shapes, checks the explicit three-atom responses at every order and proves the rigidity of the normalized moment pair $(1/k,1/k^2)$. The general triangular test assumes the response determinants and the later nonzero tail column. The general two-atom test takes nonvanishing of the higher scalar responses as a hypothesis. The power supplement below supplies this input for its specific leading responses. The dynamical expansions, the determinant for every multiplicity above two in Section 8 and the analytic remainders are manuscript proofs.

## Power drifts

[Supplement](power-drifts.pdf) · [TeX](power-drifts.tex) · [Lean statements](PowerStatement.lean) · [Checks](powers/)

For a common mass $r(w)\sim\kappa w^\theta$, positive integers are exactly the exceptional exponents at three or more equal atoms. At two atoms add $1/2$ and the reciprocals $1/k$ with $k\ge 3$ and $[x^{k+2}]M(-2x)<0$ in the formal series. For each exceptional exponent and each positive $\kappa$ one can choose two distinct finite shapes and a path with that leading term giving exact equality at every sufficiently small scale. Section 6 gives the smallest pairs of tail counts for the exceptional reciprocals below $1/2$.

In the supplement, Lean proves uniqueness and existence over the rationals for the scalar formal power series, the exact prime denominator bounds of Proposition 2.1 and nonvanishing of all coefficients. This supplies the missing scalar input to the two-atom triangular test for the leading responses. Lean also proves the injectivity of the five displayed readings and the algebraic cancellation criterion for the two leading terms at a new moment. The dynamical expansions, identification of the rows, asymptotic sign count, construction of collision paths and sharp tail counts are paper proofs. From this directory run

~~~sh
for f in check_powers.py finite_tails.py low_from_polynomial.py denominator_blocks.py
do
  python3 -B "powers/$f" || exit 1
done
for i in 1 2 3; do pdflatex -halt-on-error power-drifts.tex || exit 1; done
~~~

Python 3.12.3 and SymPy 1.14.0 suffice for the four additional checks.

## Verification

Run the nine main paper checks with assertions enabled. Python 3.12.3 and SymPy 1.14.0 were used for verification. Only `check_drift.py` and `check_low_orders.py` require SymPy. The integer part of `verify_angles.py` certifies at least 1009 orders with a zero among orders 1 through 2048 for two equal atoms. Its decimal comparisons sample selected orders and do not certify global minimizers. The uniqueness theorem applies above an unspecified uniform order threshold.

From this directory run

~~~sh
for f in check_orders.py verify_cancellation.py verify_double.py \
         verify_limits.py verify_radius.py challenge_resonance.py \
         check_drift.py check_low_orders.py verify_angles.py
do
  python3 -B "checks/$f" || exit 1
done
for i in 1 2 3; do pdflatex -halt-on-error paper.tex || exit 1; done
~~~

From the repository root with the pinned toolchain, run

~~~sh
lake build AtomPerturbations
lake env lean -t0 -j1 -DwarningAsError=true papers/equal-atom-stability/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/equal-atom-stability/Audit.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/equal-atom-stability/PowerStatement.lean
lake env leanchecker -v AtomPerturbations
lake env leanchecker -v --fresh AtomPerturbations
~~~
