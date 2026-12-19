# Uniform estimates across finite partitions

The two-scale estimate in Section 3 fixes the radii at $R^{-1}$ and
$R^{-1/2}$. Here the second exponent can be chosen anywhere in $[0,1]$
*after* the small exceptional mass has been removed. The same proof
handles any fixed finite number of observations. It also gives a direct
estimate for the rapidly decaying majorant used in the short-arc argument.

## Inputs and conclusion

Use the invariant self-similar product laws of [Section 3](paper.tex).
Let $I$ be a nonempty finite set. For each $i$ take a compact family
$\mathcal S_i$ of linear maps into a real normed space $Y_i$ and an
exponent $u_i$ with $u_i<D_i(P)$ throughout $\mathcal S_i$.
The spaces $Y_i$ can have different dimensions.

For **each** target we use the exact projected log-ball limits,
lower semicontinuity of $D_i$, and the one-scale deletion estimate
from Section 2 for compact families at strictly admissible exponents.
In particular we can use the latter at slightly larger exponents
than the $u_i$. The original [fixed-scale proof](TwoScaleStatement.lean)
only needs a single deletion exponent for the coarse family.
The stronger inputs here matter when either observation can be first,
or when its allotted interval becomes arbitrarily short.

Fix $0<\rho\le 1$. There are $H,B,a>0$ such that for all sufficiently
large $R$ and every choice $P_i\in\mathcal S_i$ one can find
$\xi\le\mu$ with
\[
  1-\xi(X)\le H R^{-a}.
\]
The following bound holds simultaneously for all choices of priorities
$k_i\in\mathbb N$, widths $w_i\ge 0$ with $\rho\le\sum_i w_i\le 1$,
centres $y_i$, and radii $r_i$. Put
\[
   s_i=\sum_{k_j\le k_i} w_j,\qquad p=\sum_i w_i u_i .
\]
Require $r_i\le R^{-s_i}$ only when $w_i>0$. Then
\[
  \xi\{x:\ \|P_i x-y_i\|\le r_i\ \text{for all }i\}\le B R^{-p}.
\]
Tied priorities share their right endpoint. A zero-width test imposes
no upper bound on its radius. A layer of positive width can be
arbitrarily short. All constants may depend on the finite families,
their exponents and $\rho$.

For instance, give the coarse map $T$ width $\theta$ and the fine map
$P$ width $1-\theta$. For the same $\xi$, all $0\le\theta\le 1$ and
all centres,
\[
  \xi\{\|Px-y\|\le R^{-1},\ \|Tx-z\|\le R^{-\theta}\}
      \le B R^{-((1-\theta)u+\theta v)}.
\]
This includes $\theta$ depending on $R$. The statement for the
invariant laws is in [PartitionStatement](PartitionStatement.lean).
The two-target specialization is in
[ProductPartitions](../../formal/ProductFibres/ProductPartitions.lean).

## A common restriction

Start with $m$ equal logarithmic steps, each with contraction $t$.
At any step, each observation has a one-scale restriction $\nu_i\le\mu$
at radius $(1+d)t$. Here $d t$ bounds the observed diameter of each
stopped cylinder on the source support. Use the common submeasure
\[
    \alpha=\mu-\sum_i(\mu-\nu_i),
\]
where subtraction of positive measures takes the positive part.
Its loss is at most the sum of the individual losses and
$\alpha\le\nu_i$ for every $i$. See
[CommonMass](../../formal/ProductFibres/CommonMass.lean).

Choose the fine restrictions recursively on the fresh tails with
observations $P_i C$ for the stopped frame $C$. Compactness and
[frame invariance](FramesAndCaps.md) supply uniform constants at
each of the finitely many stages. Combine the coarse and fine
restrictions by fractional reweighting. This uses the same coarse
restriction and the same tail restrictions regardless of which event
will be tested.

Now let $n_i$ be arbitrary nonnegative integer allocations with
$\sum_i n_i\le m$. Pick a first occupied priority and remove one of
its slots. Every still-active deadline, including a tied deadline,
decreases by exactly one. On the chosen coarse test a cylinder
either contributes zero or lies in the enlarged ball up to null sets.
On the remaining tests the pullback divides the radii by $t$.
The fractional estimate thus multiplies the coarse cap and the
tail cap. Induction gives a bound of order
$t^{\sum_i n_i u_i}$ for the full intersection, for **one**
retained measure and all such allocations and priorities.
See [LayerAllocation](../../formal/ProductFibres/LayerAllocation.lean),
[JointWindow](../../formal/ProductFibres/JointWindow.lean) and
[LayerInduction](../../formal/ProductFibres/LayerInduction.lean).

## Real widths

Compactness, lower semicontinuity and the finite index set give
a common $\eta>0$ for which $v_i=u_i+\eta$ remains strictly
admissible. Choose an integer $m$ **before** $R$ so that
\[
     m\eta\rho>\sum_i |v_i|.
\]
Run the discrete result at $t=R^{-1/m}$ with exponents $v_i$.
Round down $n_i=\lfloor m w_i\rfloor$. Each new deadline is no
later than the desired one, and
\[
 \sum_i n_i v_i
 \ \ge\ m\sum_i w_i u_i+m\eta\sum_i w_i-\sum_i |v_i|
 \ \ge\ mp .
\]
Thus even layers that round down to zero are paid for. The positive
power of $t$ in the loss becomes a positive power of $R^{-1}$.
See [LayerScales](../../formal/ProductFibres/LayerScales.lean).

## Enlargements and pair integrals

Suppose $\sum_i w_i=1$. Enlarge every radius $R^{-s_i}$ by a common
factor $L\ge1$. When $L\le R^{1-\rho}$, cut the initial interval of
length $\delta=\log_R L$ from the partition. If a cut goes through a
tied group, remove the same fraction from each member of that group.
The total remaining width is $1-\delta$ and every surviving deadline
is reduced by exactly $\delta$. For $q\ge\max_i u_i$ the lost exponent
is at most $\delta q$. Hence the enlarged window has mass at most
$B R^{-p}L^q$. This holds for **all** $L\ge1$ if $q\ge0$ and
$(1-\rho)q\ge\max_i u_i$, since the total mass bound then covers
larger $L$ after increasing $B$ to at least one. See
[CutPrefix](../../formal/ProductFibres/CutPrefix.lean) and
[WideWindows](../../formal/ProductFibres/WideWindows.lean).

Take any fixed $M>\max(0,\max_i u_i)$. Choose $q$ strictly between
these two numbers and then $\rho>0$ small enough that
$(1-\rho)q\ge\max_i u_i$. With the corresponding retained measure,
\[
 \iint R\left(1+\sum_i R^{s_i}\|P_i x-P_i z\|\right)^{-M}
        \,d\xi(x)\,d\xi(z)
 \ \le\ B\,\frac{2^q}{1-2^{q-M}} R^{1-p}.
\]
Indeed, when the expression in parentheses lies in $[2^n,2^{n+1})$,
the inner integral over that region costs at most
$R\,2^{-nM} B R^{-p}2^{(n+1)q}$. Summing gives the displayed
constant. See [DyadicDecay](../../formal/ProductFibres/DyadicDecay.lean)
and [PairKernel](../../formal/ProductFibres/PairKernel.lean).

For the two-scale choice $\theta=1/2$ this is the majorant in the
short-arc argument, with exponent $1-(u+v)/2$. The decay requirement
uses the requested projection exponents and is independent of the
target dimensions. Deriving the oscillatory kernel estimate and the
remaining steps of the absolute-continuity theorem are separate tasks.
