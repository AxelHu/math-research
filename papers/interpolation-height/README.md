<!-- 312 algebra -->
# Height growth in sequential interpolation

AxelHu, with Codex · Preprint 312 · [PDF](paper.pdf) · [TeX](paper.tex)

One interpolation row copies a stored value at each site of a basis.
It makes every remaining readout available for later use. For rational
linear forms in general position, with at least one redundant site
and rank at least two, the largest stored height is
$\Theta(\Lambda^n)$ after $n$ rows. The rate is computable. With paid
signed square outputs, the cost of every rational direction of primitive
height $h$ satisfies

$$
 \frac{\log h}{2\log\Lambda}-O(1)\le k\le
 \frac{\log h}{2\log\Lambda}+O\!\left(\frac{\log h}{\log\log h}\right).
$$

At the seven cubic sites of [Three scales for permutation moments of
quadratic phase states](https://github.com/AxelHu/math-research/tree/main/papers/phase-scales)
the single-input rate is $8$. Arbitrary histories give
$10.6126993219<\kappa\le\Lambda\le10.7$. Whether $\Lambda=\kappa$
remains open.

In the alternating three-phase family, the unique optimal local wiring,
up to symmetry, is $A(5,1,5,1),A(3,0,1,5),C(2,1,3,1)$.
Here $A=1246$ and $C=0146$, the labels are mirrored after each row,
and zero means a zero input. The other numbers are delays in rows.
Changing the zero to $3j-1$ for positive integers $j$ gives a strictly
increasing sequence of rates tending to $\kappa$. Outside that family and the optimizer,
the unique maximum is attained at `A(3,4,1,0) A(0,2,1,3) C(2,1,0,1)`
with rate between $10.60652936$ and $10.60652938$.
This is the maximum for delay cap 4 and the second largest rate for
caps 5 through 13. For $d\ge14$ the second largest rate occurs at
$j=\lfloor(d+1)/3\rfloor$. The short-delay checker covers caps 1 to 3.
Every fixed basis period, even for the general model, has a maximizing program with finite delays.
The upper bound for conjugate-phase comparison uses a base of at least
$\kappa^4>12685.37879$. The matching lower cost in the paper applies
to sequential interpolation with square outputs.

## Verification

Run the commands from the project root in Bash. The examples use
Python 3.12 and GCC 13.3, C++17 with signed 128-bit integers and
double precision. The Python programs use the standard library only.
The computations take no stored search results, network inputs or
random seeds. Leave Python assertions enabled. The command below
stops on a failed check, including a failed generator in the pipeline.

~~~sh
set -eo pipefail
mkdir -p .local/interpolation
out=.local/interpolation
python3 -B tools/check_height.py
python3 -B tools/check_height_short.py
python3 -B tools/interpolation_wiring.py
for name in covers period upper
do
  g++ -O3 -std=c++17 -ffp-contract=off -Wall -Wextra -Werror \
      "tools/check_height_$name.cpp" -o "$out/$name"
done
"$out/covers"
python3 -B tools/height_period_weights.py | "$out/period"
nice -n 15 "$out/upper"
~~~

[The rational checker](../../tools/check_height.py) recomputes all
35 single-input bounds, the four-row gain $4546/225$, both local
matrices, their dyadic bounds, three delayed transfer examples and
the root interval. It verifies the near-optimal determinant in two
different state spaces by polynomial interpolation at 38 rational
points, and checks the strict half-plane bound at radius $1/3$.

[The wiring example](../../tools/interpolation_wiring.py) builds
both permutations at each of the seven sites and decodes the final
matchings. No intermediate row descriptions are passed to the decoder.
It checks all earlier links, the terminal blocks and the coefficient
pair over the rationals. Optional arguments select the target, the
number of three-row blocks per multiplier, and whether to print the
fourteen permutations in zero-based output-to-input order.

~~~sh
python3 -B tools/interpolation_wiring.py --target 6 1 --blocks 1 --show
~~~

This example has 332 copies and yields
$(-5/3072)(6+z)t^2$. For $p=17$ one of the two coefficients vanishes.
This demonstrates the construction without optimizing small orders.

## Certificates and expected output

| Computation | Result in the reference run |
|---|---:|
| [Alternating cover](../../tools/check_height_covers.cpp), 14 endpoints, factor 13 | 35 sign orbits |
| Alternating cover, 18 endpoints, factor 10.606 | 1477 sign orbits |
| [Period checker](../../tools/check_height_period.cpp), AAC | 13824 patterns, 2 positive and 18 negative endpoint checks |
| Period checker, ACC | 864 patterns, 0 endpoint checks |
| Period checker, CCC | 216 patterns, 0 endpoint checks |
| [Unrestricted cover](../../tools/check_height_upper.cpp), factor 10.7 | 32681 template orbits |

The last calculation is the long one. Allow tens of minutes on one
CPU core. It is independent of the proof of the optimum for the
alternating family. Floating point is used to search for a cover.
Only integer inequalities on actual vertices or integer convex
combinations can certify a successor. The queue must empty, and a
resource-limit exception gives no conclusion. Counts can depend on
the compiler and processing order. The reference run checked
18,301,360 joint corner conditions, sometimes by a common envelope.
See [the hull arithmetic](../../tools/interpolation_hull.hpp) and
[the seven-site coefficients](../../tools/interpolation_seven.hpp).

The period checker needs the output of
[the rational interval generator](../../tools/height_period_weights.py).
It treats every fixed delay, without imposing a maximum delay. Its
least positive Bernstein lower bounds, in AAC, ACC, CCC order, have
numerators 28305187, 14913670700, 28528728968 over $2^{35}$.
At the two positive-sign exceptions the lower bound is
$-61761453/2^{35}$. The respective weight is at most $1/16$
outside the specified family. At the eighteen negative-sign
exceptions the true coefficient is exactly zero by the checked
quartic determinant. They encode a single program.

The [short-delay checker](../../tools/check_height_short.py) evaluates
1344, 3392 and 107892 wirings at caps 1, 2 and 3, respectively. It
uses integer block matrices, Newton identities and Schur reduction.

## Formal verification

[The Lean library](../../formal/InterpolationHeight.lean) uses
Lean 4.29.0 and Mathlib v4.29.0.
[Statement.lean](Statement.lean) restates selected results with their
hypotheses. [Audit.lean](Audit.lean) checks the exported modules,
including their transitive axioms.

| Module | Scope |
|---|---|
| [Selection](../../formal/InterpolationHeight/Selection.lean) | Simultaneous bounded integer selection for a real row and prime-indexed rational rows |
| [Growth](../../formal/InterpolationHeight/Growth.lean) | Finite rate bounds, root limits under the cut and closing hypotheses, and the paid-terminal inequality |
| [Carries](../../formal/InterpolationHeight/Carries.lean) | Fixed-length signed digits for coprime $A>B>0$ and the signed square identity |
| [Sites](../../formal/InterpolationHeight/Sites.lean) | Two cubic evaluation identities and the integer three-phase composition |
| [Transfer](../../formal/InterpolationHeight/Transfer.lean) | Exact reduced denominator $64\cdot256^n$ after $n+1$ blocks from the specified integer matrix |
| [Envelope](../../formal/InterpolationHeight/Envelope.lean) | Upper bound from convex closure, with ordered finite-place states and a common future word |
| [Delay](../../formal/InterpolationHeight/Delay.lean) | Both trigonometric loss inequalities for arbitrary extra periods |

Run the following commands from the repository root using the pinned toolchain.

~~~sh
lake build InterpolationHeight
lake env lean -j1 -t0 -DwarningAsError=true papers/interpolation-height/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/interpolation-height/Audit.lean
lake env leanchecker -v InterpolationHeight
~~~

The reference audit passed on eight modules including the root,
243 declarations and 148 proof constants. Only propositional
extensionality, classical choice and quotient soundness were used.
Kernel replay passed for all eight modules. The circuit model, the
asymptotic cost construction, the determinant and spectral arguments,
the near-optimal classification and the permutation application are
proved in the manuscript. The Python and C++ certificates run
separately from Lean.

## Typesetting

~~~sh
cd papers/interpolation-height
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
done
~~~
