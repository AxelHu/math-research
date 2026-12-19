# A countable route to the common price

The generic-rank argument in the counting lemma of [paper 166](../product-fibres/paper.tex)
can be used earlier, inside [paper 164](paper.tex). The linear quotient
theorem in Section 8 can precede the nonlinear dimension theorem. Here
are the dependencies of this route.

1. For each class use finite paths at each step, their probabilities,
   durations and entire affine maps. Assume the exact-label entropy
   limits $h_J$ exist.
2. Assume the linear dimension minimum with the quotient costs $q_J$.
   On each invariant quotient use the linear formula
   $q_J(U)=\min_{W\supseteq U}(\dim W-\dim U+h_J(W))$ with invariant $W$.
3. For the common price let $s$ be the attained minimum with
   $r(V)=\max_x\operatorname{rank}(dG_x|_V)$ and quotient costs.
   This specifies a number before identifying it with any nonlinear
   image dimension.

## Relating quotient and label prices

Work on the direct sum of the class spaces. The single-block operators,
acting by a class rotation on one block and zero on the others, have
precisely the direct sums of invariant class subspaces as simultaneous
invariant subspaces. Indeed the identity in each group supplies the
coordinate projector. On such products the class quotient formulas
add. For $U\subseteq W$ the rank increase from $U$ to $W$ is at most
$\dim W-\dim U$, also after maximizing over the base point. Substitution
therefore preserves the minimum, both for each linear observation and
for the maximum-rank objective.

## Countable tests

For each pair of possible paths at the same step take the smallest
invariant subspace containing the differences of their values at all
arguments. For affine maps these are exactly the constraints imposed by
the translation and all linear columns. A quotient identifies the maps
if and only if this subspace lies in its kernel. For each test kernel
$V$ take the sum of all these subspaces contained in it. Finite
dimensionality reduces the sum to a finite subsum. There are countably
many possibilities $U$, all invariant, and each $U\subseteq V$ so
obtained preserves every path partition.

The Lean proof uses the actual Shannon entropy of the finite path law.
It even permits arbitrary extra terminal data for the partition comparison.
The countable list is independent of the path probabilities and times.
Passing to the assumed class limits gives $h(U)=h(V)$. Thus the same
list suffices in all the minima with label costs.

## The order of quantifiers

The [sublevel lemma](SublevelProof.md) gives simultaneous maximality of
the ranks on this list at almost every point. For each such point the
linear minimum and the maximum-rank minimum agree. Apply this first to
an analytic family of linear maps between arbitrary finite-dimensional
spaces. For $L_x=dG_x$ this proves the common price proposition, using
only the two linear formulas and step 3 above. The proof never chooses
a minimizing subspace measurably.

[ClassStatement.lean](ClassStatement.lean) checks both assertions in the
original product notation. The class label limits, the linear dimension
formulas and attainment in step 3 are still mathematical inputs to those
statements. The results by themselves do not give the pointwise
linearization lower bound for nonlinear images.
