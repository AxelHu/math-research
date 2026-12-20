<!-- 197 combinatorics -->
# Finite determination of optimal chains for families of measures

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ChainOptima.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a finite measure $\mu$ on an ordered set with measurable singletons, let $D_\mu$ be the infimum of $\mu(T^c)$ over finite chains $T$. A completed optimum is a possibly infinite chain of positive point masses with cost $D_\mu$.

There is always a completed optimum. A finite optimum exists if some completed optimum is finite. Attainment with a positive gap requires **every** completed optimum to be finite and is equivalent to that condition.

If every measure in a finitely generated cone has a positive gap, then for each $L>1$ a single finite $F$ works throughout the cone,
$$
 D_\mu+(L-1)\mu(T\setminus F)\le\mu(T^c).
$$
Thus every optimizer lies in $F$ after deletion of null points. Independent changes of weights outside $F$ preserve all optimizers as long as the new weights are bounded above by $B$ times the old ones for one $1\le B<L$. The paper gives sharp two-sided estimates for the change in the optimality defect.

For closed convex cones of nonnegative measures of finite span in which every member has a positive gap, a finite minimum of linear forms is equivalent to a finite list of chains covering at least one optimum for each measure. The least sizes agree. Up to dimension three this also captures every optimal positive core in a finite set. In dimension four even a single universal optimum can coexist with arbitrarily large tied positive cores.

In dimension three, the uniform margin can fail with a universal optimum and a unique positive core at every measure. Another example has no finite linear formula even if the linear form may be selected arbitrarily at each measure.

Suppose the positive point masses of each of finitely many generators contain no infinite chain. A common finite set then works for every finite nonnegative measure whose point weights belong to the real span of the generators' point weights, with arbitrary diffuse part.

## Verification

The library uses the definitions in [preprint 185](../sharp-chain/README.md). The order relation itself need not be measurable. No bounded rank is required for the main results.

- [Completion](../../formal/ChainOptima/Complete.lean), [single-measure criteria](../../formal/ChainOptima/Criterion.lean) and [independent changes](../../formal/ChainOptima/Exterior.lean) prove the one-law results and the two-sided defect inequalities.
- [Perturbations](../../formal/ChainOptima/Direction.lean) and [the endpoint](../../formal/ChainOptima/Threshold.lean) allow an unattained secondary infimum. [Simplex induction](../../formal/ChainOptima/Face.lean) and [the cone theorem](../../formal/ChainOptima/Cone.lean) derive uniform finite determination from individual gaps. [First change](../../formal/ChainOptima/Change.lean) gives the exact interval of linearity and classifies the optimizers at its endpoint.
- [Hereditary families](../../formal/ChainOptima/UniformReduction.lean), [arbitrary subclasses](../../formal/ChainOptima/Subfamily.lean) and [simultaneous improvements](../../formal/ChainOptima/JointLaw.lean) prove the finite reductions. [Well ordering](../../formal/ChainOptima/WellOrdering.lean), [submeasures](../../formal/ChainOptima/Dominated.lean) and [real spans](../../formal/ChainOptima/Truncation.lean) give the remaining measure criteria and finite linear formulas.
- [Three-dimensional obstruction](../../formal/ChainOptima/Obstruction/Basis.lean) and [cubic values](../../formal/ChainOptima/Obstruction/Cubic.lean) construct the full positive part of an independent three-generator real span and rule out any finite menu of linear forms. The [three- and four-dimensional examples](../../formal/ChainOptima/Obstruction/Hierarchy.lean) separate finite values, all positive cores and the common margin.
- [Families](../../formal/ChainOptima/Positive/Model.lean), [common winners](../../formal/ChainOptima/Positive/Spanning.lean), [three-dimensional implication](../../formal/ChainOptima/Positive/Compact.lean) and [plane margins](../../formal/ChainOptima/Positive/Plane.lean) prove the positive results of Section 4. The parameters may be redundant. The minimum list result is stated as an equivalence for any fixed index set. [Sharpness](../../formal/ChainOptima/Positive/Sharpness.lean) checks the three counterexamples against the same family predicates.

The remaining illustrative examples are manuscript arguments. The Lean proof uses finiteness of the zero sets and does not state their numerical bound in the nested case.

~~~sh
lake build ChainOptima
lake env lean -t0 -DwarningAsError=true papers/chain-optima/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/chain-optima/Audit.lean
lake env leanchecker -v ChainOptima
lake env leanchecker --fresh -v ChainOptima
~~~
