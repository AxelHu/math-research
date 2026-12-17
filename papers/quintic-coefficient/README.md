<!-- 143 additive -->
# One coefficient for quintic tangents

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/QuinticCoefficient.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Take a nonconstant parametrization of the Fermat quintic surface over
a finite extension of $\mathbb Q_2$, with nonlinear image. Let $H$
be its degree after reduction and cancellation in **any one** source
coordinate. Let $m$ be the degree of its tangent-line map and $m_0$
the degree remaining from that map in the same coordinate. Then
$m\ge H$. If $m=H$ there is no loss in the tangent map: $m_0=m$.
If $m=H+1$ and $H\ge4$, then $m_0\ge H-1$.

This removes the good-reduction hypothesis in [Two scales for
quintic tangents](../quintic-scales/). The leading point variation
may now have poles. Polarizing the plane quadric controls the
determinant independently of these poles. One coefficient of the
residual point then bounds the local losses, with a base divisor
taking its place if an auxiliary coordinate vanishes identically.

The comparison does **not** add the degrees of different components
of a reduction tree. In particular it is not a classification of
rational curves on the quintic.

## Verification

**Selected checks, not an end-to-end formalization.** The library
checks the polarization and contracted determinant identities,
the meromorphic degree argument, characteristic-two expansions in
the local frames, order inequalities and the final divisor sums.
The finite certificate derives all three numerical conclusions from
the stated order data. The geometry, variation, regularity and
valuation arguments giving these data remain manuscript proofs.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build QuinticCoefficient
lake env lean -t0 -DwarningAsError=true papers/quintic-coefficient/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/quintic-coefficient/Audit.lean
lake env leanchecker -v QuinticCoefficient
~~~

The audit follows dependencies from all declarations in the five local
modules. To replay external imports as well, use
`lake env leanchecker --fresh -v QuinticCoefficient`.
