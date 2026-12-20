# Zero topological entropy for rotating slice records

[Paper](paper.pdf) · [TeX](paper.tex) · [Reader statements](Statement.lean) · [Axiom audit](Audit.lean) · [Lean entry](../../../../formal/SliceOscillations/Entropy.lean) · [Exact finite checks](verify_words.py)

This supplement to [Preprint 194](../../paper.pdf) applies the
[uniform mean return of finite frames](../weyl/paper.pdf) to the
whole closed history of a typical observation.

## Result

Let $a_n$ be the number of projected level-$n$ cylinders containing
a typical offset $y$ at a typical angle $x$, multiplied by $(125/169)^n$
and divided by the projected density. Count every address at overlaps.
The state carries the phase and all future values. The map $S$ rotates
the phase and discards the first value. Put

$$
H=\overline{\{S^i(x,a):i\ge0\}},\qquad
X=\bigcap_{m\ge0}\overline{\{S^i(x,a):i\ge m\}}.
$$

Both $H$ and $X$ have topological entropy zero. The same ambient cover
entropy is zero for every nonempty subset of $H$. On each nonempty
forward invariant subset the restricted map also has cover entropy zero.
All conclusions hold simultaneously for the given observation.

For any fixed frame and any positive separation, the number of
independent bits observable within a window of length $n$ is $o(n)$
uniformly over all starts. In particular every set of independent
binary sampling times with that separation has zero upper Banach
density.

## Argument

A finite view of a state records the angle and the first $d$ values.
At every tolerance one can choose a single positive lag $L$ so that
the distance from a view to the view $L$ steps later has small mean
over every sufficiently long orbit segment. The length threshold may
depend on $L$.

For each residue modulo $L$, label the first view and then label a
view whenever the accumulated length since the preceding label reaches
$\delta$. Use a finite quantizer with $M$ labels of diameter at most
$\delta$, leaving a blank at every unlabelled step. Two records with
the same word stay within $3\delta$ throughout. The number of labels
is at most $L$ plus the total lag displacement divided by $\delta$.

For every $\gamma>0$, words with at most $\rho n$ labels number at most

$$
\exp\big((Me^{-\gamma}+\gamma\rho)n\big).
$$

Choose $\gamma$ first, then $\rho$, then the lag and finally the window
threshold. This gives arbitrarily small exponential rates at every
fixed resolution. No uniform return in the maximum distance is assumed.

## Verification

| [Proof modules](../../../../formal/SliceOscillations/Entropy) | Result |
| --- | --- |
| `Drift`, `Budget`, `Coding` | Lag chains, reset counts and equal-word distances |
| `Weights`, `Labels` | Exact exponential weights and representatives of attained words |
| `Small`, `Criterion` | Subexponential dynamical covers in uniform spaces |
| `FiniteViews`, `Main` | Product uniformity and the rotating slice application |
| `Thin` | Uniform bounds for separated patterns on arbitrary intervals |

From the repository root run

```sh
lake build +SliceOscillations.Entropy
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/entropy/Statement.lean
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/entropy/Audit.lean
lake env leanchecker -v SliceOscillations.Entropy.Drift \
  SliceOscillations.Entropy.Budget \
  SliceOscillations.Entropy.Coding \
  SliceOscillations.Entropy.Weights \
  SliceOscillations.Entropy.Labels \
  SliceOscillations.Entropy.Small \
  SliceOscillations.Entropy.Criterion \
  SliceOscillations.Entropy.FiniteViews \
  SliceOscillations.Entropy.Main \
  SliceOscillations.Entropy.Thin \
  SliceOscillations.Entropy
```

Run `python3 verify_words.py` in this directory with the Python
standard library. The test exhausts 327,680 finite lag chains and
9,841 weighted words, including exact threshold hits and lags longer
than the sample. All checks use integers.
