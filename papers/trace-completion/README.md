<!-- 149 algebra -->
# Completing a restricted quadratic form to a nonsingular bilinear map

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/TraceCompletion.lean) · [Statements](Statement.lean) · [Coordinates](CoordinateStatement.lean) · [Audit](Audit.lean)

Let $H$ be the trace-zero hyperplane in $M=\mathbb F_{q^{m+1}}$ over
$F=\mathbb F_q$. A symmetric bilinear map on $H^2$ with prescribed
first component $xw-\kappa yz$ needs at least $m$ more scalar outputs
to avoid a zero on two nonzero inputs. The product between the two
axes would then be a division product of dimension $m$.

For fixed $m\ge13$ and sufficiently large $q$ the minimum is impossible
when that product is isotopic to field multiplication or to the cyclic
twist $X Z^\sigma-c X^\sigma Z$, where $\sigma$ generates the Galois
group and $N(c)\ne1$. For prime $m$ this includes every symmetric
axis product, and if $\kappa\in F$ there is no restriction on the
axis product.

For nonsquare $-\kappa$ and odd $q$, quadratic extension squaring uses
$m+1$ more outputs. The result restricts a proposed one-coordinate
saving in a full quadratic Sidon graph. It does not bound general Sidon
sets or arbitrary nonlinear constructions.

## Verification

**Selected algebraic steps, not the whole proof.** Lean checks the
norm obstruction from the overlap relation, the quadratic factor test,
the polar factorization in the field case, and the complete coefficient
comparison from the missing twisted row identity to a radical. It also
checks the two shift equations for a transposed support, the final
kernel count, and the resulting full-graph obstruction.

[CoordinateWidth](../../formal/TraceCompletion/CoordinateWidth.lean)
proves the dimension lower bound by opposite-axis restriction and
checks the upper construction directly for the two stated coordinates.
In odd characteristic, the graph on $H^2$ of
$(x,y)\mapsto(x^2-\kappa y^2,2xy)$ is Sidon **if and only if**
$-\kappa$ is nonsquare in $M$. If $t^2=-\kappa$, the two linear
constraints $\operatorname{Tr}(y)=\operatorname{Tr}(ty)=0$ have a
nonzero solution as soon as $[M:F]>2$. The vectors $(ty,y)$ and
$(-ty,y)$ then give a pair-sum collision in $H^2$.
[The independent statement](CoordinateStatement.lean) specializes
the general linear-functional proof to the field trace.

The geometry of the axis strata, the rank arguments, descent and
point estimates, the classification input and its reduction to the
shift equations remain manuscript proofs.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build TraceCompletion
lake env lean -t0 -DwarningAsError=true papers/trace-completion/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/trace-completion/CoordinateStatement.lean
lake env lean -t0 -DwarningAsError=true papers/trace-completion/Audit.lean
lake env leanchecker -v TraceCompletion
lake env leanchecker --fresh -v TraceCompletion
~~~
