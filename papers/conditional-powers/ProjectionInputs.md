# A common entropy increment for a distribution of frames

[Projection statement](ProjectionStatement.lean) · [Implementation](../../formal/ConditionalPowers/ProjectionInputs.lean) · [Use in Lemma 2.1](PastProjectionStatement.lean) · [Use in Lemma 3.2](FewProjectionStatement.lean) · [Use in the physical tail](TailProjectionStatement.lean)

Let $\xi$ be the actual image of the product Bernoulli address law under
the coding map. Keep the positive letter weights, the defining affine
recursion, uniform contraction and the code bound of the paper. Assume
that for every linear projection $Q$ into the fixed coordinate space
the almost sure log-ball limit is $D(Q)$, and that $D$ is lower
semicontinuous. These remain inputs to this argument.

We prove both invariance on the closure of the normalized stopped
frames and the uniform grid statement used in Section 2. In particular
there is no input about the **speed** of the pointwise entropy limits.

## Passing to normalized frames

A realized ordinary stopping word specifies a finite cylinder of
positive probability. Prepending it to an independent address yields
the original law conditioned on the cylinder. This follows from the
explicit stopped-law identity. Under the affine recursion a projection
of the prepended code differs by a similarity from the normalized
framed projection of the fresh code. Its law is absolutely continuous
with respect to the original projection law. The two log-ball limits
agree by differentiation of measures. The inverse identity follows
by substitution. The lower singular values of the normalized frames
are bounded below, so their operator-norm closure contains only
invertible maps. Lower semicontinuity gives the two inequalities
using the element and its inverse.

[AddressFrames](../../formal/ConditionalPowers/AddressFrames.lean)
uses the same [local-dimension](../../formal/ProductFibres/PartDimension.lean)
and [similarity](../../formal/ProductFibres/SimilarityDimension.lean)
arguments as the proof of Lemma 3.1 in Product fibres.

## Why a single block length can be chosen

Fix a compact family $S$ with $D>s\ge 0$. Enlarge it to the compact
family $K=S\cup\{PC:P\in S,\ C\in\overline{\mathcal C}\}$, where
$\mathcal C$ is the set of actual normalized stopped frames. There
are numbers $s<u<b<a<\min_K D$ when $S$ is nonempty. The empty
case is immediate.

Let $H_m(Q)$ denote the finite entropy of the coordinate grid applied
to $e^m Qx$, clipped beyond a common support bound. At a fixed $Q$
the exact log-ball limit gives the lower entropy rate. Changing $Q$
by a sufficiently small amount moves every observation by at most
one grid unit at that fixed scale. The loss of entropy under this
change is at most $|J|\log 5$, where $J$ is the coordinate index set.
Consequently the relatively open sets
\[
     U_m=\operatorname{int}_K\{Q:H_m(Q)\ge a m\}
\]
contain each $Q\in K$ for all sufficiently large integers $m$. The
starting index may depend on $Q$. This argument works even with
mass on grid boundaries.

For each probability $\nu$ on $K$, one has $\nu(U_m)>b/a$ eventually.
For a fixed $m$ this strict inequality defines an open set of
probabilities by the open-set inequality for weak convergence.
The space of probabilities on $K$ is compact. Starting at any
prescribed $m_0$, finitely many such open sets cover it. Hence
there is $N$ such that every probability admits a **single**
$m\in[m_0,N]$ with $\nu(U_m)>b/a$. For the finite distribution of
frames at a stop, nonnegativity then gives
\[
       \sum_w p_w H_m(PC_w)\ge b m.
\]
The choice depends on the distribution. All the words in this sum
use the same length. See [LawWindows](../../formal/ConditionalPowers/LawWindows.lean),
[SelectBlock](../../formal/ConditionalPowers/SelectBlock.lean) and
[LocalGridGain](../../formal/ConditionalPowers/LocalGridGain.lean).

## Accumulation

At physical time $t$ start from the original projection $P$ and stop
each address at time $t$. The actual conditional tail law is the
original address law. Finite entropy comparison on the grid gives
\[
 H_{t+l}(P)\ge H_t(P)+\sum_w p_w H_l(PC_w)-C\quad(l\ge 0).
\]
Here $C$ depends on the uniform support bound and target dimension
only. This calculation uses the new stop of the original address
at each time. Iteratively composing normalized frames could lose
the compact lower bound on singular values.

Take $m_0\ge 1$ so that $(b-u)m_0\ge C$. The chosen length advances
entropy by at least $um$. Repeat until fewer than $N$ units remain.
The comparison for the final real length loses at most $C$. Thus
\[
                 H_L(P)\ \ge\ u L-(uN+C)
\]
for every $L\ge0$, uniformly over $P\in S$. The clipping index at
time $L$ is common to all projections and can be taken to be the
ceiling of $e^L$ times the uniform support bound. This is the
quantifier order of the original grid input.

[GridJump](../../formal/ConditionalPowers/GridJump.lean) verifies the
comparison. [GridMixture](../../formal/ConditionalPowers/GridMixture.lean)
handles unrealized zero-mass words. [AccumulateGrid](../../formal/ConditionalPowers/AccumulateGrid.lean)
and [UniformFromFrames](../../formal/ConditionalPowers/UniformFromFrames.lean)
apply the result to the actual stopped system.

The three application checks eliminate the grid and frame hypotheses
from the previously verified statements at this revision. The physical
tail check still takes the conditional convolution bound, deletion rate
and transverse test as separate hypotheses.

## Literal probability laws in the two physical propositions

The formula for a cell refers to an event in the original address
space. Let $T$ read a stopped word, $L$ be its integer grid label,
$C=\{L(T)=c\}$, and $B$ be the deleted set of words. For $\mu(C)>0$
the measure on the kernel is
\[
  \lambda_c=(\operatorname{proj}_{\ker P}Z(T))_*
      \big((\mu(\cdot\mid C))|_{\{T\notin B\}}\big).
\]
Here the notation $T\notin B$ means that the read word is retained.
In particular the denominator is $\mu(C)$ even when all words of
the cell are deleted. The following results compare, at the level of
measures, both sides of the finite implementation.

* [OriginalCellLaw](../../formal/ConditionalPowers/OriginalCellLaw.lean)
  computes the initial mass by summing the disjoint fibers of $T$.
  It proves that the pushforward of the restricted conditional law is
  exactly the finite measure indexed by the active words.
* [AtomicConvolutionPower](../../formal/ConditionalPowers/AtomicConvolutionPower.lean)
  iterates the additive convolution of measures starting at the unit
  mass at zero. Induction, tested against arbitrary measurable
  nonnegative functions, identifies its $q$th power with the weighted
  sum over ordered $q$-tuples. In particular distinct words with equal
  images keep all of their multiplicities.
* [ConvolutionCellCap](../../formal/ConditionalPowers/ConvolutionCellCap.lean)
  applies these facts on any finite measured partition. A positive
  integer-label event belongs to the actual range. One orthonormal
  coordinate map converts the tuple bound to a ball of the same radius
  around any ambient center.
* [FullCellPower](../../formal/ConditionalPowers/FullCellPower.lean)
  gives the [full statement](ConvolutionStatement.lean) with actual
  stops, a common deleted set, then *every* positive-probability floor
  event and every ball center. The projection dimension tolerance is
  chosen before the compact family. The power, constants and exponent
  are fixed before the terminal scale.
* [ProjectionPhysicalBand](../../formal/ConditionalPowers/ProjectionPhysicalBand.lean)
  proves the [physical statement](BandProjectionStatement.lean) for
  raw bounded matrix subprobabilities. The only transverse test uses
  the ambient orthogonal projection. Joint lower semicontinuity on
  moving unit directions follows by composing with the continuous map
  that appends the row. On a common open neighborhood the test passes
  to kernel coordinates at no loss of radius.

The two proof inputs for each target dimension are the almost sure
pointwise log-ball limit and lower semicontinuity on the space of all
observations. Strictness must still be proved for a given family, as
must the transverse small-ball estimate for its parameter laws.
