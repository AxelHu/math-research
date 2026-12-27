# Observed translation differences and two cyclic sources

[Paper 346](../README.md) · [Moving windows](../centre/README.md) · [How changes of denominator affect both infima](../margins/README.md) · [Lean audit](AuditExamples.lean)

These examples separate three questions. Which word pairs force a subspace? How can the choice of denominator change the minimizing subspace? When can a small fraction of all words determine the limit? The proofs here supply the illustrations on [page 5](../paper.pdf#page=5), [page 14](../paper.pdf#page=14), [page 16](../paper.pdf#page=16) and [page 18](../paper.pdf#page=18), together with the examples in the window note.

## Which vectors must we keep?

Suppose every map is $f_a(x)=b_a+rx$, with a common $0<r<1$, and start with the zero family. A test compares two words of length $m$ between the same two endpoints. Each word must have positive probability outside the discarded event. For that pair form

$$
                    v_{u,w}=f_u(0)-f_w(0).
$$

The two linear parts are $r^m I$. Thus [their difference is constant](ObservedTests.lean#L81) even if the origin lies outside the terminal affine hull. The state graph connects any two active states, and transport [leaves each candidate unchanged](ObservedTests.lean#L52). One can therefore test [membership of $v_{u,w}$](ObservedTests.lean#L89) in a single space.

For any finite list of observed tests, [the least compatible solution](ObservedTests.lean#L121) is their span at every active state. There is a small geometric point here. Each vector [lies in the direction space](ObservedTests.lean#L103) of the conditional affine hull, so imposing the hull constraints does not shrink the span. Tests in the list may use different endpoint pairs.

[The sparse witness equivalence](ObservedTests.lean#L151) now says that a family is forced precisely when an independent list of observed differences spans its value at one active state. For one fixed row, enumerate independent subsets of its finite difference list, including the empty set. For each span, merge the words with difference in that span and evaluate the score. This still presumes access to the row and the geometry.

## Two phases

Choose a uniform initial phase and advance one phase per letter. Attach independent fair bits $b$, independent also of the phase. Take $f_{i,b}(x)=2i+b+rx$. With two phases and $r=1/3$ let $a=\ln 2/\ln 3$. The only candidates are the zero and full directions. The full direction costs one. [The other cost](WorkedValues.lean#L34) depends on how the sample is counted.

| Observation | Cost at zero | Winner |
|---|---|---|
| Any single admissible positive length | $a$ | Zero |
| The original triangle, $n=2,L=2$ | $2a$ | Full |
| The original triangle, $n=4,L=2$ | $3a/2$ | Zero |

The [strict comparisons](WorkedValues.lean#L19) use $4>3$ and $8<9$. The statement also gives the second value, for each pair of phases.

With no central letters and $L=2$ the lengths are $1,2,2,3$. Equal phases select the middle two. Opposite phases select the extremes. Each selected occurrence has weight $1/2$. In both cases the visit mass is $W=1$ and the letter mass is $Z=2$. For every rational $0<r<1$ the [entropy per letter](WorkedValues.lean#L197) is exactly one bit.

With $n=0,L=1$ and opposite phases, $W=Z=1/2$ and the product of the two marginal probabilities is $1/4$. The absolute deviation of a single phase indicator from its mean is $1/2$ everywhere. Hence [both errors equal $1/4$](WorkedValues.lean#L225), attaining the coefficient $1/2$ in the [finite estimate](../centre/README.md#a-finite-estimate).

## Three phases

Now take $r=2/5$. The construction of the law works at any positive period $d$. The shift by $d$ letters is ergodic on the bits in each phase, and the unit shift cycles the phases. This gives [ergodicity](ClockSource.lean#L68). Splicing two independent halves of the same phase preserves their law, giving [absolute continuity at a cut](ClockSource.lean#L115). Either half recovers the phase. Conditional independence excludes any additional common information. The [common state](ClockSource.lean#L182) is therefore the phase up to relabelling.

The [row mass](ClockSource.lean#L267) is $1/d$ if $i+m\equiv j\pmod d$, and zero otherwise. In an admissible row [conditioning fixes the phase](ClockSource.lean#L261), leaving the bits independent. The phase contributions to a difference cancel, so the image at a common terminal point [determines all $m$ bits](ClockExample.lean#L54). This gives [entropy $m$](ClockExample.lean#L76) and [Hausdorff dimension](ClockExample.lean#L177)

$$
                    \alpha=\frac{\ln 2}{\ln(5/2)},\qquad 2/3<\alpha<1 .
$$

At period three fix the same state at both ends. Write $K=n+L$. With a positive denominator $z$ the two [costs](ClockExample.lean#L206) are $\alpha Z/z$ and $1$. The true denominator $Z$ selects zero. Each of the following replacements selects the full direction instead.

| Window | $W$ | $Z$ | Replacement $z$ | Cost at zero |
|---|---|---|---|---|
| [$n=0,L=2$](ClockExample.lean#L324) | $1/3$ | $1$ | $KW=2/3$ | $3\alpha/2$ |
| [$n=3k+2,L=1$](ClockExample.lean#L335), $k\ge0$ | $1/3$ | $K/3$ | $K L^2\pi_s^2=K/9$ | $3\alpha$ |

The [joint theorem](ClockExample.lean#L351) uses the same six maps, law and fixed pair for both reversals. The first shows a finite error. The second persists at arbitrarily large central lengths with width one. This leaves intact the asymptotic formula for $KW$ on nonempty windows and the product formula when the widths tend to infinity.

## Rare long words

For $k\ge2$ give length one weight $k-1$ and a longer length weight one. The longer words have fraction $1/k$ in either sample. The [two mean lengths](WorkedValues.lean#L123) are

$$
        \ell(1,k)=2-\frac1k,\qquad
        \ell(1,k^2)=k+1-\frac1k .
$$

In the quadratic case the longer words carry a fraction $k^2/(k^2+k-1)\to1$ of the letters. [Only this sample has the universal recovery guarantee](WorkedValues.lean#L134) of §7. The quantifier ranges over systems and fixed pairs for which the observations are eventually admissible. Particular sources can succeed even with the linear choice.

## Verification

Use Lean 4.29.0 with the locked dependencies. From the project root, with the library available, run

~~~sh
lake build OneStatePair
bash papers/one-state-pair/examples/verify.sh
~~~

The script compiles the [window estimate](../centre/Centre.lean), the [perturbation argument](../margins/Stability.lean), these four proof modules and the audit in a new directory under `.lake`. It prints types and axiom reports for 46 theorems and checks six dependency paths. The default command replays these seven modules. Add `--fresh` to replay the full import closure of the audit in a fresh kernel.

Axel Hu sponsored this work. AI systems carried out the research, writing and formalization. No human authorship is claimed.
