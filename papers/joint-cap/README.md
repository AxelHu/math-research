<!-- 167 geometry -->
# Simultaneous tube estimates and the minimum Rényi spectrum

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/JointCap.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a finite affine system write the linear parts as $e^{-\ell_i}U_i$, where $\ell_i>0$ and $\|U_i\|\le1$. A nonempty compact observation family is closed under $P\mapsto PU_i$. For each order $q\in[0,\infty]$ the minimum of the upper Rényi dimensions equals the minimum of the lower dimensions and can be obtained from finite tests. An observation attaining both minima may depend on the order. No separation or invertibility is required.

For $q>1$ and any exponent strictly below this minimum, one equivalent measure controls inverse images of balls simultaneously over different centers, widths, observations and small Lipschitz perturbations. Its reciprocal density has the corresponding strong moment. An upper information dimension hypothesis gives this conclusion at some order above one. Section 5 gives a tree of retained prefixes at each **fixed** cutoff. The final scale-dependent cutoff gives separate estimates at the respective scales. Compare the restrictions for [projections](../tangent-bands/) and [moving observations](../observed-bands/).

When every tube in a cover can choose its own observation, the critical dimension can be smaller than every projected set dimension. We compute it by selecting a subset of words with small maximal cell masses in all observations. Section 7 realizes the critical value on a compact set on which all allowed observations preserve dimensions of every subset and all orders of every probability law. At the critical value the nonlinear conclusion uses a prescribed countable list of moduli, which can include all positive Hölder exponents. Below the critical value Section 8 constructs Ahlfors regular subsets for all allowed $C^1$ maps. Its local estimate has a constant $C_{F,\varepsilon}$ depending on the map. The logarithmic bound is uniform for the linear family.

## Verification

The Lean library proves the following parts under the hypotheses in the [statement file](Statement.lean). The finite geometric grid conditions are explicit hypotheses on labels.

- [Affine systems](../../formal/JointCap/Law.lean), [composition](../../formal/JointCap/Bind.lean) and [first crossings](../../formal/JointCap/Stop.lean) work from a finite self-affine probability equation, allowing repeated labels and overlaps. [Pullback](../../formal/JointCap/Space.lean) controls the Lipschitz error, and [cliques](../../formal/JointCap/Clique.lean) give the charge inequality for all the hitting children of a tube.
- [Grid](../../formal/JointCap/Grid.lean), [moments](../../formal/JointCap/GridMoment.lean), [converse](../../formal/JointCap/GridReverse.lean) and [infinite order](../../formal/JointCap/GridInfinity.lean) use actual cell masses. The lower certificate assumes a bound on the number of labels per clique. The converse assumes each cell is a clique. [Certificate](../../formal/JointCap/Certificate.lean) combines a first crossing with a Shannon gap, a strictly contracting small positive moment and the geometric hit bound. It also gives the finite-order pressure certificate.
- [Mixed covering](../../formal/JointCap/MixedCover.lean) proves the adaptive cardinality bound from a heavy cell in every nonempty subtable. [Greedy deletion](../../formal/JointCap/Greedy.lean) gives a finite restriction from an assumed union bound.

The compactness and limiting arguments, simultaneous change of measure, nested prefix tree, dimension identities and constructions of regular subsets are manuscript proofs. The order-one continuity argument uses the exact affine label formula in [paper 151](../orbit-images/).

~~~sh
lake build JointCap
lake env lean -t0 -DwarningAsError=true papers/joint-cap/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/joint-cap/Audit.lean
lake env leanchecker -v JointCap
lake env leanchecker --fresh -v JointCap
~~~
