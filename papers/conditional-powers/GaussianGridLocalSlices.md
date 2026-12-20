# Length on the whole projection and local geometry of the fibres

Use the notation of [Slicing the rotating Gaussian grid](GaussianGridSlices.md).
Thus $\mu$ is the uniform law on the 169-map system $K$ in the plane,
$d=\log169/\log125$, $\pi_v(z)=\operatorname{Re}(vz)$,
$N_v=\pi_v K$ and $\sigma_v=(\pi_v)_*\mu$.

## Statement

For Lebesgue-almost every $\theta\in\mathbb R$, set $v=e^{i\theta}$.
Then $N_v$ has positive length and $\sigma_v$ and
$\mathcal L^1\!\restriction N_v$ are mutually absolutely continuous.
In particular, for Lebesgue-almost every $y$ **in the whole projected
set**, the conditional source law at $y$ is exact dimensional of
dimension $d-1$ and its support equals the whole fibre. The geometric slice $K_{v,y}$ has Hausdorff dimension
$d-1$ and satisfies
$$
 \dim_H(K_{v,y}\cap U)=d-1
 \quad\text{for every open }U\subseteq\mathbb C
 \text{ meeting } K_{v,y}.
$$
The exceptional values are discarded before choosing $U$ or a point of
the fibre. The [formal statement](GPLocalSlicesStatement.lean) uses the
Lebesgue restriction explicitly.

The earlier zero-dimensional exceptional bound controls absolute
continuity and the $\sigma_v$-almost everywhere conclusions. The stronger
claims here use a further almost-everywhere recurrence argument. Their
angular exceptional set is proved Lebesgue-null.

## 1. A quantitative recurrence condition

Let $u=b/125$. A word of length $n$ rotates the tail to the
observation direction $v_n=v u^{-n}$. The open set
$\mathcal O_\delta$ used in the
[$G_\delta$ proof](../../formal/ConditionalPowers/GPExceptionalTopology.lean)
consists of the directions $w$ for which a compact $C$ and an open
$V$ satisfy
$$
 \pi_w C\subseteq V,\qquad \mu(C^c)<\delta,\qquad
 \mathcal L^1(V)<\delta.
$$
If $w\notin\mathcal O_\delta$, any Borel set of full $\sigma_w$
measure has length at least $\delta$, by inner regularity of $\mu$
and outer regularity of length. If $\sigma_v$ is nonsingular, the
largest measure dominated by both $\sigma_v$ and length has positive
mass. Membership in $\mathcal O_\delta$ bounds that mass by $2\delta$.
Thus $v$ is outside one of these open sets for a fixed countable
sequence $\delta\downarrow0$.

Poincaré recurrence for translation by the argument of $u^{-1}$ on
$\mathbb R/(2\pi\mathbb Z)$ applies to each complementary set.
Consequently for almost every $\theta$, some $\delta>0$ and infinitely
many $n$ have $v_n\notin\mathcal O_\delta$. We use the
[same scales](../../formal/ConditionalPowers/GPRotationRecurrence.lean)
for every observation $y$ and every null set at this $v$.

## 2. Why overlaps cause no loss

Write $S_a$ for the similarity of a word $a$ of length $n$, and put
$r_n=125^{-n}$. Directly,
$$
 \pi_v(S_a z)=F_a(\pi_{v_n}z),\qquad
 F_a(t)=\pi_v(S_a0)+r_n t .
$$
Let $Z$ be a Borel $\sigma_v$-null set. The event that the observation
lies in $Z$ still has probability zero after conditioning on **each**
address cylinder $a$, because each has probability $169^{-n}>0$.
The conditional suffix has the original Bernoulli law. Hence
$\sigma_{v_n}(F_a^{-1}Z)=0$ for each word. This
[pullback](../../formal/ConditionalPowers/GPProjectedCylinders.lean)
conditions on a symbolic prefix. Projected intervals can overlap, and a
value shared by several projected cylinders satisfies the argument in
every one of them.

Take any $y\in N_v$, choose any address over $y$ and use its prefix
$a$ at a recurrent scale. The whole projected cylinder lies in
$\overline B(y,25r_n)$ because the source has diameter at most $25$.
Thus the pullback of $\overline B(y,25r_n)\setminus Z$ has full
$\sigma_{v_n}$ measure. Scaling its length gives
$$
 \frac{\mathcal L^1(\overline B(y,25r_n)\setminus Z)}
      {\mathcal L^1(\overline B(y,25r_n))}
 \ \ge\ \frac{\delta}{50}.
$$
No $y\in N_v\cap Z$ can be a Lebesgue density point of $Z$.
The [density theorem](../../formal/ConditionalPowers/GPRecurrentDensity.lean)
therefore gives $\mathcal L^1(N_v\cap Z)=0$. Enlarging an arbitrary
null set to a Borel null set gives the required reverse absolute
continuity. Together with the earlier result this proves
[measure equivalence](../../formal/ConditionalPowers/GPLengthEquivalence.lean).

## 3. Open pieces of a slice

Apply the result at all the directions $v_n$ simultaneously. This is
allowed because there are countably many rotations, each preserving
angular null sets. For every word $a$, the affine function $F_a$ takes
the exceptional observation values for $v_n$ to a null set. Discard
the countable union of these images. Whenever $y=F_a(z)$ and
$z\in N_{v_n}$, the remaining $z$ gives a slice of dimension $d-1$.
This implication holds for every branch over $y$.

For the support conclusion let $\kappa_y$ be the conditional source
law and $C_a=S_a K$. For each Borel set $B$, disintegration gives
$
 (\pi_v)_*(\mu\!\restriction C_a)(B)
   = \int_B \kappa_y(C_a)\,d\sigma_v(y).
$
In particular $Z_a=\{y:\kappa_y(C_a)=0\}$ is null for this restricted
pushforward. On the symbolic cylinder $a$, the source always lands in
$C_a$, so the same conditional suffix argument yields
$\sigma_{v_n}(F_a^{-1}Z_a)=0$. Equivalence on $N_{v_n}$ and the affine
change of coordinates now show that for almost every $y$, every
branch with $y\in F_a(N_{v_n})$ has positive conditional mass. This
[simultaneous statement](../../formal/ConditionalPowers/GPConditionalSupport.lean)
handles all the overlaps.

Given $x\in K_{v,y}\cap U$ with $U$ open, follow any address of $x$
far enough that its entire prefix cylinder lies in $U$. Its positive
conditional mass puts $x$ in the support of $\kappa_y$. The reverse
inclusion follows from disintegration and closedness of the slice.
Every open piece meeting the slice therefore has positive conditional
mass, so exact dimensionality gives the lower bound $d-1$. The
dimension of the whole slice gives the upper bound, proving the
[local assertion](../../formal/ConditionalPowers/GPLocalSlices.lean).
