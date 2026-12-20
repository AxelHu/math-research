# Weyl means and a moving-lag obstruction on rotating slices

[Paper](paper.pdf) · [TeX](paper.tex) · [Reader statements](Statement.lean) · [Axiom audit](Audit.lean) · [Lean entry](../../../../formal/SliceOscillations/Weyl.lean) · [Finite comparison](verify_windows.py)

This supplement to [Preprint 194](../../paper.pdf) applies the
[stationary classification](../scalars/paper.pdf) to upper and lower
means over arbitrary starting positions. The moving-lag result also
uses the [monotone window estimates](../extrema/paper.pdf).

## Fixed observables

Let $a_n$ be the number of projected level-$n$ cylinders containing a
typical offset $y$ at a typical angle $x$, multiplied by $(125/169)^n$
and divided by the projected density. Retain every address at overlaps.
Write $Tz=z+\alpha$ for the irrational rotation, $\ell(z)$ for the
projected length, and $m$ for uniform probability on the circle.

A continuous function $F$ of the angle and future sequence yields
$u_i=F(T^i x,(a_{i+j})_{j\ge0})$. Define

$$
P_F(c)=\int F(z,(c\ell(T^jz))_{j\ge0})\,dm(z).
$$

On the scale set $C_X$ of the limiting hull, this function has a
minimum $A$ and a maximum $B$. For every $\varepsilon>0$ and all
sufficiently large $n$, every length-$n$ mean of $u$ lies within
$\varepsilon$ of $[A,B]$. Each point of the interval is attained
to that accuracy by windows starting arbitrarily late.

If the integrand at $0\le c\le1$ is between its values at zero and
one, the endpoints are given by those two scales. This applies to
every positive absolute power of every signed finite filter, with
arbitrary continuous weights depending on the phase.

## Fixed and changing lags

Let $G_{s,n}(k)$ be the mean of $(a_{i+k}-a_i)^2$ for $s\le i<s+n$.
For fixed $k$ its supremum over $s\ge L_n$ tends to

$$
D(k)=\int(\ell(z+k\alpha)-\ell(z))^2\,dm(z)
$$

for any cutoffs $L_n$. This is positive for every $k>0$. The lags
with $D(k)<\varepsilon$ have bounded gaps for each $\varepsilon>0$.

Take any further cutoffs $K_n$ and positive radii $\delta_n\to0$.
Put $B_n=\{k\ge K_n:\operatorname{dist}(k\alpha,0)<\delta_n\}$.
There is a strict separation

$$
\sup_{k\in B_n}D(k)\longrightarrow0,\qquad
\sup_{k\in B_n,\ s\ge L_n}G_{s,n}(k)
 \longrightarrow\int\ell^2\,dm>0.
$$

The starting point and delay have no upper bounds here. For each
finite collection of initial coordinates a single fixed positive
return also gives arbitrarily small average displacement of that
frame, including its phase, uniformly on the whole orbit closure.

## Verification

| [Proof modules](../../../../formal/SliceOscillations/Weyl) | Content |
| --- | --- |
| `Windows` through `Clipping` | Empirical limits, invariance, support and continuous tests |
| `Uniform` through `Envelope` | All-start bounds, arbitrarily late intervals and endpoint limits |
| `Profile`, `Optimal`, `Radial`, `Filters` | Stationary classification, extremal scales and signed filters |
| `Differences` through `Nonuniform` | Covariance, monotone majorant, two separate windows and changing delays |
| `Recurrence`, `Frames`, `FrameReturns`, `Main` | Closed orbit and finite-frame returns |

From the repository root run

```sh
lake build +SliceOscillations.Weyl
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/weyl/Statement.lean
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/weyl/Audit.lean
lake env leanchecker -v SliceOscillations.Weyl.Windows \
  SliceOscillations.Weyl.Empirical \
  SliceOscillations.Weyl.Invariance \
  SliceOscillations.Weyl.Support \
  SliceOscillations.Weyl.Clipping \
  SliceOscillations.Weyl.Uniform \
  SliceOscillations.Weyl.Attain \
  SliceOscillations.Weyl.Exact \
  SliceOscillations.Weyl.Envelope \
  SliceOscillations.Weyl.Profile \
  SliceOscillations.Weyl.Optimal \
  SliceOscillations.Weyl.Radial \
  SliceOscillations.Weyl.Filters \
  SliceOscillations.Weyl.Differences \
  SliceOscillations.Weyl.MaxPair \
  SliceOscillations.Weyl.Moments \
  SliceOscillations.Weyl.Anchor \
  SliceOscillations.Weyl.Pairing \
  SliceOscillations.Weyl.ReturnBound \
  SliceOscillations.Weyl.Nonuniform \
  SliceOscillations.Weyl.Recurrence \
  SliceOscillations.Weyl.Frames \
  SliceOscillations.Weyl.FrameReturns \
  SliceOscillations.Weyl.Main \
  SliceOscillations.Weyl
```

In this directory run `python3 verify_windows.py` with the Python
standard library. The script computes each of 48 two-digit projection
covers by two exact integer sweeps. It periodizes their lengths to
check finite covariance and comparison identities. It also exhausts
45,927 short cases of the sliding argument. The periodization and its
three test scales are confined to this finite example.
