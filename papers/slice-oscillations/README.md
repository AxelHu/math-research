<!-- 194 geometry -->
# Oscillation of cylinder counts on rotating planar slices

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SliceOscillations.lean) · [Statements](Statement.lean) · [Representatives](RecoveryStatement.lean) · [Audit](Audit.lean)

How many pieces of a self-similar set meet a line? Take the maps
$z\mapsto a+z/b$ with $b=-117+44i$ and the $13$ by $13$ Gaussian
integer grid centred at zero. Write $K$ for the attractor, $\mu$ for
the uniform digit law, $\pi_v z=\operatorname{Re}(vz)$ for a unit
complex number $v$, and $S=K\cap\pi_v^{-1}\{y\}$. Let $A_n(U)$ count
the level-$n$ cylinders meeting $S\cap U$ and put
$B_n(U)=(125/169)^n A_n(U)$. Omit $U$ for the whole plane. Each word
is counted once, even at an overlap in projection.

The [supplement guide](#supplement-guide) traces the argument from
inverse coordinates to zero entropy. The [verification steps](#verification)
cover the main paper and every supplement.

## Main results

For **every fixed direction** and Lebesgue-almost every real $y$,
$\liminf B_n=0$ and $\mathcal H^s(S)=0$, where
$s=\log169/\log125-1$. If the projected law is singular then the
normalized counts tend to zero at Lebesgue-almost every offset.

For **almost every angle** the projected law is equivalent to length
on $\pi_v K$. Denote its density by $f_v$ and the conditional source
probability by $\kappa$. There is one constant $0<C\le50$, common
to these angles, such that at almost every offset in the whole image
$$
 0<M=C f_v(y)=\limsup_n B_n<\infty .
$$
On the same fibre, every nonempty relatively open part has dimension
$s$ and count growth rate $\log(169/125)$.

* Let $F=\overline{S\cap U}$ and take interiors in $S$. The hit
  words of $U$ and $F$ agree at **every** level. For all windows
  $M\kappa(\operatorname{int}_S F)\le\limsup_n B_n(U)\le M\kappa(F)$.
* For every relative continuity set of $\kappa$ the upper limit is
  $M\kappa(U)$. These sets include every union of cylinders at a
  fixed depth.
* Along **every** sequence $n_j\to\infty$ with $B_{n_j}\to M$,
  all such windows simultaneously satisfy
  $A_{n_j}(U)/A_{n_j}\to\kappa(U)$.
* The boundary condition matters. An open set of arbitrarily small
  conditional mass can have $A_n(U)=A_n$ for all $n$.

Section 6 treats representatives of the hit words. Choose any point
of $S$ in each hit cylinder and place mass $(125/169)^n$ there. For
the resulting measure $\nu_n$, uniformly over all the choices,
$$
  d_{\rm BL}(\nu_n,M\kappa)=|B_n-M|+o(1).
$$
All weak limits are dominated by $M\kappa$. Along each sequence
attaining the total upper limit, the equally weighted probabilities
converge weakly to $\kappa$. For every nonnegative continuous $h$ on
the fibre one has $\limsup_n\int h\,d\nu_n=M\int h\,d\kappa$.

## Proof of the main results

The [first moment and critical covers](../conditional-powers/GaussianGridMultiplicity.md)
use the [null projection grid](../gaussian-pins/) and the
[whole-image slice theorem](../conditional-powers/GaussianGridLocalSlices.md).
The [two-window estimate](../../formal/SliceOscillations/WindowIntegral.lean)
bounds the integral of the upper limit by the mass of the active
prefixes times the same integral at the tail direction. The
[irrational rotation](../../formal/SliceOscillations/Rotation.lean)
makes this intensity constant almost everywhere. Passing to closed
windows and disintegrating gives a
[simultaneous upper bound](../../formal/SliceOscillations/WindowDensity.lean).
[Relative closure](../../formal/SliceOscillations/Closure.lean)
and [the complement inequality](../../formal/SliceOscillations/Maximizing.lean)
give the recovery theorem. The
[dense open example](../../formal/SliceOscillations/DenseWindows.lean)
uses atomlessness and countably many witnesses.

[Statement.lean](Statement.lean) spells out the fixed-direction estimates,
setwise convergence at return scales, closure invariance and the common
constant theorem with its simultaneous local conclusions.
[Main.common](../../formal/SliceOscillations/Main.lean) is the library
entry point. [RecoveryStatement.lean](RecoveryStatement.lean) gives
the [uniform error](../../formal/SliceOscillations/BLAsymptotic.lean),
[continuous test limits](../../formal/SliceOscillations/WeakRecovery.lean)
and [domination](../../formal/SliceOscillations/WeakDomination.lean)
in terms of point evaluations and conditional integrals. Tests use
measurable extensions to the plane and continuity or Lipschitz bounds
on the fibre itself. The weak $L^1$ interpretation of convergence on
Borel sets is given in the paper outside Lean. The exact numerical
value of $C$ is left open.

## Supplement guide

Write $T$ for rotation by $-\arg b$, $\ell(z)$ for the length of the
projection at angle $z$, and $H$ for the essential supremum of $\ell$.
For a typical observation, first take Lebesgue-almost every angle $x$,
then length-almost every offset $y$ in the projected set. Here
$0<f_x(y)<\infty$ and the record is $a_n=B_n/f_x(y)$. The central
comparison uses an average over levels,

$$
\frac1N\sum_{n<N}|a_n-\ell(T^n x)|\longrightarrow 0.
$$

Ordinary convergence of that difference is not asserted. Averages over
translated blocks require care about the starting time and the lags.
The guide follows the order of the arguments. The links in the first
column lead to each supplement's paper, TeX source, proof map and
reproduction notes. The last column links directly to the Lean files.

| Supplement | Main conclusion | Lean |
| --- | --- | --- |
| 1. [Inverse offsets](averages/README.md) · [PDF](averages/paper.pdf) | All bounded intervals at once, angular $L^2$ decay and the upper bound along each limiting tail direction. | [Entry](../../formal/SliceOscillations/Averages.lean) · [Statement](averages/Statement.lean) · [Audit](averages/Audit.lean) |
| 2. [Absolute Cesàro transfer](transfer/README.md) · [PDF](transfer/paper.pdf) | Exact hits and each fixed integrable mark, without regularity of the section boundary. The exceptional set may depend on the mark. | [Entry](../../formal/SliceOscillations/Transfer.lean) · [Statement](transfer/Statement.lean) · [Audit](transfer/Audit.lean) |
| 3. [Time windows](distribution/README.md) · [PDF](distribution/paper.pdf) | Joint laws for every fixed lag tuple, all moments, recurrent covariances and the threshold $H$. | [Entry](../../formal/SliceOscillations/Distribution.lean) · [Statement](distribution/Statement.lean) · [Audit](distribution/Audit.lean) |
| 4. [Spectral bands](distribution/spectrum/README.md) · [PDF](distribution/spectrum/paper.pdf) | Fourier–Bohr limits, pure point covariance on fourth harmonics, local divergence and slow returns. | [Entry](../../formal/SliceOscillations/Spectrum.lean) · [Statement](distribution/spectrum/Statement.lean) · [Audit](distribution/spectrum/Audit.lean) |
| 5. [Moving windows](distribution/orbit/README.md) · [PDF](distribution/orbit/paper.pdf) | Lags may grow with block length $n$ under $s+l_j\le An$ for every coordinate and fixed $A$. Singular lag averages diverge. | [Entry](../../formal/SliceOscillations/Orbit.lean) · [Statement](distribution/orbit/Statement.lean) · [Audit](distribution/orbit/Audit.lean) |
| 6. [Simultaneous visits](distribution/visits/README.md) · [PDF](distribution/visits/paper.pdf) | Small counts recur together with bounded waiting times. All starts and all nonnegative lag tuples are allowed for the positive frequency estimate. | [Entry](../../formal/SliceOscillations/Visits.lean) · [Statement](distribution/visits/Statement.lean) · [Audit](distribution/visits/Audit.lean) |
| 7. [Unrestricted extrema](distribution/extrema/README.md) · [PDF](distribution/extrema/paper.pdf) | For coordinatewise increasing continuous tests, the means over all starts fill the interval between the zero and length means, uniformly in lag tuples of fixed size. | [Entry](../../formal/SliceOscillations/Extrema.lean) · [Statement](distribution/extrema/Statement.lean) · [Audit](distribution/extrema/Audit.lean) |
| 8. [Limit records](distribution/paths/README.md) · [PDF](distribution/paths/paper.pdf) | Compact limit space $X$, equal phase exactly for proximal pairs, unique minimal zero section, extremal stationary laws. | [Entry](../../formal/SliceOscillations/Paths.lean) · [Statement](distribution/paths/Statement.lean) · [Audit](distribution/paths/Audit.lean) |
| 9. [Narrow strips](strips/README.md) · [PDF](strips/paper.pdf) | For every slice and every subset, the one-step factor $13$ is sharp and the two-step factor is at most $52$. | [Entry](../../formal/SliceOscillations/Strips.lean) · [Statement](strips/Statement.lean) · [Audit](strips/Audit.lean) |
| 10. [Slope certificate](certified/README.md) · [PDF](certified/paper.pdf) | A 310-interval certificate gives a uniform refinement bound and an Assouad dimension bound of $0.273750819\ldots$. | [Entry](../../formal/SliceOscillations/Certified.lean) · [Statement](certified/Statement.lean) · [Audit](certified/Audit.lean) |
| 11. [Stationary scales](distribution/scalars/README.md) · [PDF](distribution/scalars/paper.pdf) | Every stationary probability on $X$ is a unique mixture of scaled length graph laws. The graph laws admitted by $X$ are exactly the ergodic probabilities. | [Entry](../../formal/SliceOscillations/Scalars.lean) · [Statement](distribution/scalars/Statement.lean) · [Audit](distribution/scalars/Audit.lean) |
| 12. [Weyl means](distribution/weyl/README.md) · [PDF](distribution/weyl/paper.pdf) | All-start means of a fixed continuous observable fill an interval. Allowing a lag to vary inside a shrinking return set changes the squared increment law. | [Entry](../../formal/SliceOscillations/Weyl.lean) · [Statement](distribution/weyl/Statement.lean) · [Audit](distribution/weyl/Audit.lean) |
| 13. [Zero entropy](distribution/entropy/README.md) · [PDF](distribution/entropy/paper.pdf) | The full forward orbit closure and $X$ have zero topological entropy. Independent binary sampling times at fixed frame and separation have zero upper Banach density. | [Entry](../../formal/SliceOscillations/Entropy.lean) · [Statement](distribution/entropy/Statement.lean) · [Audit](distribution/entropy/Audit.lean) |

## Scope and remaining questions

* The first three supplements refine the peak estimate to
  $H\le C\le\max_z\ell(z)<14$. Whether $C=H$ remains open.
  Lean proves the comparison with a direction of length at least $C$
  and the explicit bound $12\sqrt2/(1-1/125)$. The strict bound $14$
  uses a separate [exact rational calculation](averages/upper.py).
  The unaveraged joint $L^1$ result in [Transfer](transfer/README.md)
  is a paper result.
* [Spectrum](distribution/spectrum/README.md) supplies Lean proofs of
  the spectral consequences in [Time windows](distribution/README.md).
  [Stationary scales](distribution/scalars/README.md) classifies
  stationary measures on the limit space. The existence of an
  intermediate scale is open. The classification concerns laws and
  does not identify every individual limit record.
* [Narrow strips](strips/README.md) and the
  [slope certificate](certified/README.md) give geometric bounds for
  **every** direction and offset, including arbitrary nonmeasurable
  subsets $U$. For all $n,k\ge0$,
  $A_{n+k}(U)\le\min(10(15/4)^k,11(3.74999625)^k)A_n(U)$.
  Here the finite table is checked inside Lean. The
  [Python reconstruction](certified/verify_certificate.py) provides
  an independent comparison with the stored table.
* Zero entropy controls growth on consecutive windows. It does not
  exclude independence on a sparse set of times.

## Verification

Use the repository root and the pinned Lean toolchain. The library
uses the Gaussian grid results of [Preprint 168](../conditional-powers/).
The first two commands need only Python 3.10 or newer with its standard
library. The Lean steps use the repository's `SliceOscillations` target.

```sh
python3 papers/slice-oscillations/verify.py sources
python3 papers/slice-oscillations/verify.py finite
lake build +SliceOscillations
lake env python3 papers/slice-oscillations/verify.py readers
lake env python3 papers/slice-oscillations/verify.py replay
```

1. [The driver](verify.py) checks source reachability from the
   [root module](../../formal/SliceOscillations.lean) and the presence
   of all reader files.
2. The finite checks run ten programs with assertions enabled. The
   driver compares five transcripts and reconstructs
   [the slope table](../../formal/SliceOscillations/Certified/Data.lean).
   The individual notes distinguish exact certificates from examples
   that illustrate a bound.
3. After the build, the reader pass checks 15 statement files and 14
   audits with warnings treated as errors. The [main audit](Audit.lean)
   traverses all 335 imported library modules in this family. It rejects
   unsafe declarations, new axioms and axiom dependencies outside
   `propext`, `Classical.choice` and `Quot.sound`. It reports Lean's
   generated `_unsafe_rec` compiler auxiliaries separately. Each must
   have a corresponding total definition. The audit rejects any other
   partial definition and any direct use of those auxiliaries by
   ordinary declarations. Each supplement retains its own audit.
4. The final command requests kernel replay of every module in the
   family. It uses a single worker and checks the list of replayed
   modules against the source tree. This is the most expensive step.
   Each supplement also has commands for checking a single result.
