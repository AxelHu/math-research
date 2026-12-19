# A full-dimensional projection in every direction for the 169-map system

## The statement

Write $b=-117+44i$, $R=|b|=125$, $u=b/R$ and
$\mathcal A=\{-6,\ldots,6\}+i\{-6,\ldots,6\}$. Let
$$
 X=\sum_{j\ge0} b^{-j}D_j
$$
where the digits are independent and uniform on these $a=169$ points.
Write $K$ for the attractor, $\mu$ for the law of $X$ and
$\pi_v z=\operatorname{Re}(vz)$ for $v$ on the unit circle. Put
$\sigma_v=(\pi_v)_*\mu$.

For **each** direction $v$, the compact set $\pi_v K$ has Hausdorff
dimension one and
$$
 \lim_{r\downarrow0}\frac{\log \sigma_v(B(y,r))}{\log r}=1
 \quad\text{for }\sigma_v\text{-almost every }y.
$$
The exceptional points may depend on $v$. Moreover, for every direction
in the dense $G_\delta$ set
$$
 D=\bigcap_{\ell\ge0}\ \bigcup_{k\ge\ell} B(u^k,R^{-2k}),
$$
the set $\pi_v K$ has length zero and $\sigma_v$ is mutually singular
with Lebesgue measure. The balls defining $D$ use chordal distance on the
unit circle. The argument gives a subset of the singular directions.

The [Lean statement](GPAllDirectionsStatement.lean) uses the actual
[grid](../../formal/GaussianPins/Grid.lean),
[system](../../formal/GaussianPins/Small.lean) and product probability.
The source dimension $\log 169/\log 125>1$ follows from its
[cylinder bounds](../../formal/ConditionalPowers/OriginalGPDarkLaw.lean).
The proof of the projection dimension below uses the explicit separation,
the uniform digit weights and the dense powers of $u$. It assumes no
projection-dimension formula or quantitative equidistribution estimate.

## 1. Prefix collisions

A word $w$ of length $n$ represents the point $x_w$ obtained by extending
it with the constant first symbol and subtracting the point represented by
that constant sequence. Then $|x_w|\le25$ and
$x_{wz}=x_w+b^{-n}x_z$. Define
$$
 p_v(w)=R^n\pi_v x_w,\qquad
 F_n(v)=4a^{-2n}\#\{(w,w') : |p_v(w)-p_v(w')|\le100\}.
$$
Here and below pairs are ordered and repetitions count.
[Concatenation](../../formal/ConditionalPowers/GPWords.lean) gives
$p_v(wz)=R^m p_v(w)+p_{vu^{-n}}(z)$ for $|z|=m$.

For a finite list of real numbers, shifting the centre of the collision
interval increases the number of pairs by at most a factor of four.
To see this, split the shifted interval of length 200 into two closed
halves. In the incidence matrix of either half, any row or column has
entries whose opposite coordinates lie within distance 100 of each other.
For an occupied entry $(i,j)$, its row size is at most the centred
degree of $j$, and its column size is at most the centred degree of $i$.
Charge the entry to its row if the row size fits the centred degree
of $i$. Otherwise the column size fits the centred degree of $j$.
Counting row and column charges bounds each half by twice the centred
count. See the [finite comparison](../../formal/ConditionalPowers/GPCollisions.lean).

When $m\ge1$, a collision of length $n+m$ forces a prefix collision,
since the scaled prefix gap is at most $50+100/R^m<100$. Once the two
prefixes are fixed, the tails face a shifted collision interval.
The factor four in $F_n$ therefore gives
$$
 F_{n+m}(v)\le F_n(v)F_m(vu^{-n}),\qquad 0\le F_n(v)\le4 .
$$
The [block inequality](../../formal/ConditionalPowers/GPCollisionBlocks.lean)
also includes the empty word.

## 2. Finitely many rotation offsets

Fix $n$, put $M=R^n$, and for each integer $0\le j<M$ choose $q_j\ge0$
such that
$$
 \left|M+ij-|M+ij|u^{-q_j}\right|\le1.
$$
The dense inverse powers give these offsets independently of the
initial direction. They need not be distinct. For a pair of words put
$z=v(x_w-x_{w'})$. A collision at $vu^{-q_j}$ implies
$$
 |M\operatorname{Re}z-j\operatorname{Im}z|\le250
$$
because $|z|\le50$ and $|M+ij|\le2M$. Two successful indices $j,k$
therefore satisfy $|j-k|\,|\operatorname{Im}z|\le500$ and
$M|z|\le250+2M|\operatorname{Im}z|$. Hence $|j-k||z|\le1250$.
These are the [direction estimates](../../formal/ConditionalPowers/GPDirectionGrid.lean).

Let $h$ be the length of the common prefix, with $h=n$ on the diagonal.
Off the diagonal, first-level separation gives $|z|\ge R^{-h}/2$.
Thus at most $2500R^h+1\le2501R^h$ indices succeed. On the diagonal
the same bound follows from $M=R^n$. For each fixed first word the sum
of $R^h$ over the second word is at most $4a^n$. Indeed, its maximum
$W_n$ satisfies $W_0=1$ and $W_{n+1}\le a^{n+1}+125W_n$,
and $169+4\cdot125=669<4\cdot169$.
This [prefix estimate](../../formal/ConditionalPowers/GPWordWeights.lean)
is where the ratio $125/169$ matters. Summing over pairs gives the
[uniform bound](../../formal/ConditionalPowers/GPGridAverage.lean)
$$
 \sum_{j=0}^{M-1} F_n(vu^{-q_j})\le 4\cdot2501\cdot4=40016.
$$

## 3. A single offset for many blocks

Apply the bound at $vu^{-in}$ for $0\le i<L$ and interchange the finite
sums. Some index $j$ has block sum at most $40016L/M$. The same $j$
works for all $L$ terms of this sum, although it may depend on $v,L$.
The arithmetic–geometric mean inequality bounds the product along
this progression by $(40016/M)^L$.

Let $Q=\max_j q_j$. Split a word of length $Q+Ln$ into $q_j$ initial
digits, $L$ successive blocks of length $n$, and $Q-q_j$ final digits.
The initial fragment, the empty starting block in the iteration and
the final fragment each cost at most four. Thus
$$
 F_{Q+Ln}(v)\le64\left(\frac{40016}{125^n}\right)^L.
$$
The [selection argument](../../formal/ConditionalPowers/GPBlockSelection.lean)
gives a finite $Q$ for each $n$. It does not bound the waiting time
for the required rotations.

## 4. From collisions to local dimension

If two projected infinite addresses are within $R^{-m}$, their length
$m$ prefix coordinates differ by at most $25+1+25=51$. Each prefix
has mass $a^{-m}$. Counting the prefixes whose centred row has large
mass gives
$$
 \lambda\,\sigma_v\{y:\sigma_v(B(y,R^{-m}))\ge \lambda\}\le F_m(v)
 \qquad(\lambda>0).
$$
The [measure argument](../../formal/ConditionalPowers/GPMassEstimate.lean)
allows arbitrary overlaps between projected cylinders.

Given $\delta>0$, choose $n>0$ with $125^{n\delta}>40016$ and take
$m=Q+(L+1)n$. The probability of a local slope below $1-\delta$ at
radius $125^{-m}$ is at most
$$
 64\,125^{Q(1-\delta)}
 \left(\frac{40016}{125^{n\delta}}\right)^{L+1}.
$$
This is summable in $L$. By Borel–Cantelli the lower estimate holds
eventually almost everywhere. Consecutive logarithms of these radii have
ratio tending to one, so ball monotonicity extends the bound to all
small radii. Take a countable sequence of tolerances decreasing to zero.
See the [scale calculation](../../formal/ConditionalPowers/GPBlockScales.lean)
and [passage to all scales](../../formal/ConditionalPowers/SharpScalePassage.lean).

For the reverse bound, differentiate Lebesgue measure with respect to
$\sigma_v$. The derivative is finite $\sigma_v$-almost everywhere.
At such a centre, comparing closed balls of radius $r/2$ to open balls
of radius $r$ gives $\sigma_v(B(y,r))\ge c(y)r$ for small $r$ with
$c(y)>0$. This [ambient estimate](../../formal/ConditionalPowers/GPLineUpper.lean)
completes the [all-directions proof](../../formal/ConditionalPowers/GPAllDirections.lean).
The mass distribution bound then gives $\dim_H\pi_v K=1$.

## 5. The null directions and sharp examples

The recurrent set $D$ uses the forward powers $u^k$. Prefix
concatenation uses $u^{-k}$. Every tail of the forward orbit
is dense, so the defining open sets are dense. At each recurrent time
$k$, every point of $R^k\pi_vK$ lies within
$$
 R^{-k}\frac{12}{1-R^{-1}}+\frac{12}{R-1}
$$
of an integer. Indeed the digits and $b$ are Gaussian integers,
the tail after scaling contributes the second term, and the error of the
direction contributes the first. Eventually the bound is strictly less
than $1/4$. The difference set of $\pi_v K$ then misses $1/(2R^k)$
for arbitrarily large $k$. By Steinhaus the compact image has zero
length. This is the existing [lattice argument](../../formal/GaussianPins/Mask.lean).
Together with the full-mass property it gives mutual singularity.

The [application](../../formal/ConditionalPowers/GPSharpness.lean)
constructs the required rank and cost data for this source using the
zero subspace and the plane. Their costs are $\log169/\log125$ and
zero. The [integer and noninteger examples](SharpEndpoints.md) now give
the exact common exceptional locus of dimension
$k(m-k)-(\lceil t\rceil-k)$ for every $0<k<t\le m$ without a
projection input. Every direction in $D$ also yields a compact null
set of dimension $k$ on which every mixed $k$-arm star, at every tuple
of pins, has null image and a law mutually singular with volume.
The argument concerns this fixed source and these examples.
