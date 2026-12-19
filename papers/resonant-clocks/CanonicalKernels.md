# Which observations leave the dimension unchanged?

Work on an open connected set $\Omega$ and use the notation of the
[dimension formula](paper.tex). Write $q(V)=\sum_J\dim(\pi_{V_J})_*\mu_J$.
The results here use the attained dimension formulas for the observations
under discussion. The [Lean statement](CanonicalStatement.lean) isolates
these inputs, as well as the exact-label limits and the nested quotient
formulas described in [the common-price proof](ClassProof.md).

## One kernel for all analytic observations

For an analytic map $G$ let $U$ be the **least** invariant minimizer of
$r_G(V)+q(V)$, ordered by inclusion. It exists. For every real analytic
$F$, of any finite target dimension, the following are equivalent.

1. The images under $G$ and under $(G,F)$ have the same dimension.
2. On some nonempty open subset of $\Omega$,
   $dF_x$ vanishes on $U\cap\ker dG_x$.
3. The same vanishing holds at every point where the rank of
   $dG_x|_U$ equals $r_G(U)$.

The open set in item 2 can be chosen without any mass condition.
The regular locus in item 3 depends only on $G$ and $U$.
Adding the quotient $\pi_U$ itself costs zero dimension. There is also an analytic characterization. Fix any linear realization
$L$ of the quotient, so $\ker L=U$. At every regular point in item 3
there is a local real analytic factorization $F(x)=B(G(x),Lx)$.
Here $B$ is defined and analytic on an ambient neighbourhood of the
observed pair. Conversely the existence of such a factor at just
one point of $\Omega$, even a critical point, suffices for item 1.
One can fix $U$ and $L$ before choosing the output dimension and $F$.
There is no assertion of global constancy on disconnected fibres.

### Proof

For each finite path law use the entropy of the entire map modulo $V$.
The partition for $V\cap W$ is the joint partition. The one for $V+W$
is a common coarsening. The chain rule and conditioning inequality give
submodularity. Divide by positive times, sum and take limits to get the
same inequality for label costs $h$. Now
$q(V)+\dim V=\min_{A\supseteq V}(h(A)+\dim A)$ on invariant subspaces.
Intersect and sum two attaining superspaces. This proves submodularity
of $q$, since dimension is modular.

The rank of a linear map on subspaces is submodular. For the maximum
rank $r_G$ this remains true. Choose a point simultaneously maximizing
the two ranks on $V\cap W$ and $V+W$. Each rank maximum holds on a dense
open set by a nonzero analytic minor. Evaluate the linear inequality
there and bound the right hand side by the two maxima. Thus the score
is submodular, and intersections of minimizers are minimizers.
A minimizer of smallest dimension lies in every other one.

If the joint price is unchanged, every joint optimizer $W$ also
optimizes $G$ and has $r_{G,F}(W)=r_G(W)$. Thus $U\subseteq W$.
At a regular point for $G$ on $W$, equality of the ranks forces
$dF$ to vanish on $W\cap\ker dG$, hence also on $U\cap\ker dG$.
This proves item 2. Within the open patch of item 2 choose a point
maximizing the joint rank on $U$. Its joint rank is at most $r_G(U)$,
so the maxima agree. Testing at $U$ proves item 1, and rank equality
at every regular point proves item 3. Item 3 implies item 2.

For the analytic assertion take $H=(G,L)$. Its derivative has kernel
$U\cap\ker dG$. Its rank is $\operatorname{codim}U$ plus the restricted
rank of $G$. At a regular point $x$ choose a linear projection $A$
onto the range of $dH_x$ and a projection $R$ onto its kernel. The
map $(R,AH)$ has invertible derivative at $x$, hence a local analytic
inverse $\psi$. In these coordinates the derivative of $AH$ is onto
the second factor. The rank bound near $x$ then forces $A$ to detect
all of $\operatorname{im}dH$. It follows that $F\circ\psi$ has zero
derivative in the first coordinate on a small product neighbourhood.
Fix that coordinate at $Rx$. Composing the resulting slice with $A$
gives the promised analytic function on the ambient space. Conversely
any such factor gives item 2 by differentiation.

See [AnalyticClosure](../../formal/ResonantClocks/AnalyticClosure.lean),
[ClassClosure](../../formal/ResonantClocks/ClassClosure.lean),
[AnalyticFactor](../../formal/ResonantClocks/AnalyticFactor.lean),
[ClassFactor](../../formal/ResonantClocks/ClassFactor.lean) and the
[independent statement](FactorStatement.lean).

## A pointwise test involving every extra row

Use the exact-label objective for a linear map $P$. Let $d$ be its
minimum and $U$ its least optimizer. For an extra map $L$ the price
stays at $d$ precisely when $U\cap\ker P\subseteq\ker L$.
The dimension of the space of all such scalar rows modulo the old
rows equals
\[
 \dim\ker P-\dim(U\cap\ker P)
   =\operatorname{codim}U-h(U)-(\operatorname{rank}P-d).
\]
This follows from rank-nullity on $U$ and on the whole space.
In particular, at full dimension the price rises for every new row
if and only if $h(U)=\operatorname{codim}U$.

The least label optimizer belongs to the fixed countable family in
[ClassProof](ClassProof.md). Indeed each test contains a representative
of the same cost and no greater rank. For an analytic family $P_x$ with
attained pointwise prices, the generic objective therefore attains its
minimum at a typical point, even if generic attainment has not been
assumed. The least optimizer and price are constant almost everywhere
on an open domain of positive mass. On this single full-measure set the
test works for every extra linear map, even if its target and the map
are chosen after the point. The rank criterion only needs attainment
of the augmented minimum. See [CanonicalObservation](../../formal/ResonantClocks/CanonicalObservation.lean)
and the uniform statement [all_linear_targets](CanonicalStatement.lean).
The quotient and label least optimizers need not be identified to use
either statement.

## A shorter strictness test

Use any family of tests with the whole space at cost zero. Only the
attained formulas for $P$ and its one-row augmentations are needed here.
Put $k=\operatorname{rank}P$. Full price $k$ and a strict increase
for every new row are together equivalent to
\[
 \operatorname{rank}(P|_V)+h(V)>k
 \quad\text{for each test with }h(V)<\operatorname{codim}V.
\]

Indeed any test of cost at least its codimension has score at least
$k$ by rank-nullity. Equality forces $\ker P\subseteq V$, so every
new row raises the score on this test. Conversely a cheaper test
tying at $k$ omits a vector of $\ker P$. A functional killing $V$
and detecting that vector is a new row which does not raise the
price. A cheaper test below $k$ already precludes full price.
Attainment of the augmented minimum matters at this step.
See [StrictTests](../../formal/ResonantClocks/StrictTests.lean).
