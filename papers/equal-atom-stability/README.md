<!-- 221 probability -->
# Identifying perturbations of equal atoms in rank-two meet and join dynamics

AxelHu, with Codex · Preprint 221 · [Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/AtomPerturbations.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a law near equal leading atoms, we recover the gaps and the tail from the logarithmic product correction. Section 8 gives a two-term test for three or more leaders. A mass tending to zero more slowly than the perturbation is sufficient. At any prescribed positive linear slope the counterexample chooses a path with that slope. It does not assert equality along every such path. Sections 11–12 treat factorial growth, oscillating coefficients and truncation on the reference laws.

## Lean coverage

The [Lean library](../../formal/AtomPerturbations.lean) proves that the power sums from any fixed positive order onward determine the positive entries of a summable tail with multiplicity. The total mass then determines its diffuse part. Newton's identities recover the finite gap multiset. The library gives the first distinct datum of two inequivalent shapes, checks the explicit three-atom responses at every order and proves the rigidity of the normalized moment pair $(1/k,1/k^2)$. The general triangular test assumes the response determinants and the later nonzero tail column. The two-atom test assumes nonvanishing of the higher scalar responses. The dynamical expansions, the determinant for every multiplicity above two in Section 8 and the analytic remainders are manuscript proofs.

## Verification

Run the nine checks with assertions enabled. Python 3.12.3 and SymPy 1.14.0 were used for verification. Only `check_drift.py` and `check_low_orders.py` require SymPy. The integer part of `verify_angles.py` certifies at least 1009 orders with a zero among orders 1 through 2048 for two equal atoms. Its decimal comparisons sample selected orders and do not certify global minimizers. The uniqueness theorem applies above an unspecified uniform order threshold.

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
lake env leanchecker -v AtomPerturbations
~~~
