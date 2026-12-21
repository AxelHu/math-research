<!-- 219 combinatorics -->
# Contacts and domination on cones

AxelHu, with Codex · Preprint 219 · [Paper](paper.pdf) · [TeX](paper.tex) · [Supplement](supplement.pdf) · [Supplement source](supplement.tex) · [Lean library](../../formal/ContactProfiles.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

When a nonnegative maximum of linear forms on a cone vanishes, how many pieces are needed to witness failure of domination? The main article relates sharp local counts to contact heights, gives an integral criterion and shows how two regularity exponents can be varied independently. The supplement continues with Sections 15–27. It distinguishes heights attained on the original cone from maxima on the compact quotient and gives an increment test at a first failure. See also the [two-form test](../exposure-length/paper.pdf).

## Lean coverage

The library `ContactProfiles` proves Theorem 3.1 on compact sections, including $\Omega(t)=o(t)$ and the sharp comparison $(\gamma A)^\kappa\le B\le A^\kappa$ with $\kappa=1/(1-\gamma)$. The limsups take values in the extended nonnegative reals, including zero and infinity. The proof of the lower inequality uses a compact maximum of a penalized objective and the tangent inequality for a concave power. For Theorem 15.1 in the supplement the library proves the contact reduction, the equality of the attainable height sets before taking suprema, the minimum formula and the domination and stability criteria. The geometric construction of the quotient, existence of the ambient minimizing lifts and the saturation property over a dense subset are inputs. The sharpness examples and the later classification remain manuscript proofs.

## Verification

The [finite checks](checks/) use Python 3 with assertions enabled. The first four scripts test the main paper and the last five test the supplement. The finite instances do not establish the existence or limiting results. From this directory run

~~~sh
for f in check.py check_integral.py check_regularity.py check_transition.py \
         check_attainment.py check_dual.py check_full.py check_joint.py check_minimal.py
do
  python3 -B "checks/$f" || exit 1
done
for f in paper supplement
do
  for i in 1 2 3; do pdflatex -halt-on-error "$f.tex" || exit 1; done
done
~~~

From the repository root with the pinned toolchain, run

~~~sh
lake build ContactProfiles
lake env lean -t0 -j1 -DwarningAsError=true papers/cone-contacts/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/cone-contacts/Audit.lean
lake env leanchecker -v ContactProfiles
~~~
