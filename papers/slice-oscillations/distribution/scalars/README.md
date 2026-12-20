# Stationary laws are mixtures of scaled length records

[Paper](paper.pdf) · [TeX](paper.tex) · [Reader statements](Statement.lean) · [Axiom audit](Audit.lean) · [Lean entry](../../../../formal/SliceOscillations/Scalars.lean) · [Finite check](verify_residuals.py)

This supplement to [Preprint 194](../../paper.pdf) uses the
[all-word inverse offset law](../../averages/paper.pdf) to classify the
stationary probabilities on the [space of limit records](../paths/paper.pdf).

## Classification

Let $x$ be a typical angle and $y$ a typical offset in the projected
set $N_x$. Here typical refers to Lebesgue measure on the circle and
then Lebesgue measure restricted to $N_x$. Write $a_n$ for the number
of level-$n$ cylinders whose projections contain $y$, multiplied by
$(125/169)^n$ and divided by the projected density at $y$. The space
$X$ consists of the limits of the pairs

$$
(T^n x,(a_{n+i})_{i\ge0})
$$

along sequences $n\to\infty$. Its shift advances both the angle and
the sequence. Write $\ell(z)$ for the length of $N_z$, $m$ for uniform
probability on the circle and

$$
\Gamma_c(z)=(z,(c\ell(T^i z))_{i\ge0}),\qquad
\nu_c=(\Gamma_c)_*m,\qquad
C_X=\{c\in[0,1]:\nu_c(X)=1\}.
$$

Every stationary probability on $X$ is a unique mixture of the
$\nu_c$ with $c\in C_X$. The ergodic probabilities are exactly those
graph laws. In a stationary sample $(z,u)$, the quotient $u_0/\ell(z)$
recovers the random scale almost surely. It is independent of the
uniform phase and stays constant at all future times.

The compact set $C_X$ contains both endpoints. Write $Y$ for the
support of $\nu_1$ and $D=C_Y$. Then $D$ is a common compact
multiplicative set containing both endpoints and $C_XD\subseteq C_X$.
For $0\le a\le1$ and $0<b\le1$ the support of $\nu_a$ is contained in
that of $\nu_b$ exactly when $a/b\in D$. If $D$ contains points
strictly below and arbitrarily close to one, then $D=C_X=[0,1]$.

Whether intermediate scales occur is open here. The classification
holds almost surely under each stationary probability. It does not
assign a scale to every individual limit record.

## Proof and reproduction

Each record admits a lift to weak limits of the residual offsets
at occupied prefixes. Their densities satisfy an inequality under
prefix averaging. The loss equals the decrease of the means under
the projected product probabilities. Mixing and truncation then
control the discrepancy in the length measure. A stationary cross
difference removes the dependence on the chosen lift.

| [Proof modules](../../../../formal/SliceOscillations/Scalars) | Content |
| --- | --- |
| `Weak` through `Residual` | Common weak limits, length domination and concatenation |
| `Densities` through `Bernoulli` | Change of variables and the prefix identity for projected probabilities |
| `Distance` through `Flatten` | Contraction, continuous approximation and the defect identity |
| `Kernels` through `Proportions` | Jointly measurable truncation errors and stationary cross differences |
| `Independence` through `Extreme` | Product law, unique mixtures and ergodicity |
| `Supports` through `Main` | Geometry of supports and the gap alternative |

From the repository root run

```sh
lake build +SliceOscillations.Scalars
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/scalars/Statement.lean
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/scalars/Audit.lean
lake env leanchecker -v SliceOscillations.Scalars.Weak \
  SliceOscillations.Scalars.Atoms \
  SliceOscillations.Scalars.Bounds \
  SliceOscillations.Scalars.Phase \
  SliceOscillations.Scalars.Descendants \
  SliceOscillations.Scalars.Residual \
  SliceOscillations.Scalars.Densities \
  SliceOscillations.Scalars.Prefix \
  SliceOscillations.Scalars.Transport \
  SliceOscillations.Scalars.Tests \
  SliceOscillations.Scalars.Bernoulli \
  SliceOscillations.Scalars.Distance \
  SliceOscillations.Scalars.Oscillation \
  SliceOscillations.Scalars.Mixing \
  SliceOscillations.Scalars.Flatten \
  SliceOscillations.Scalars.Kernels \
  SliceOscillations.Scalars.Truncation \
  SliceOscillations.Scalars.Approximation \
  SliceOscillations.Scalars.Stationarity \
  SliceOscillations.Scalars.Cross \
  SliceOscillations.Scalars.Proportions \
  SliceOscillations.Scalars.Independence \
  SliceOscillations.Scalars.Scales \
  SliceOscillations.Scalars.Mixtures \
  SliceOscillations.Scalars.Extreme \
  SliceOscillations.Scalars.Supports \
  SliceOscillations.Scalars.Gap \
  SliceOscillations.Scalars.Geometry \
  SliceOscillations.Scalars.Inclusion \
  SliceOscillations.Scalars.Main \
  SliceOscillations.Scalars
```

In the paper directory run `python3 verify_residuals.py`. The program
uses the Python standard library. For each of four integer directions
it checks all $169^3$ words of length three and all six pairs of distinct
times in increasing order. It also checks the exact defect identity
for a finite sequence of clipped prefix averages. These calculations
are examples, independent of the Lean proof.
