# Inverse branch offsets and the distribution of counts on rotating slices

[Companion paper](paper.pdf) · [TeX](paper.tex) · [Paper 194](../paper.pdf) · [Reader statements](Statement.lean) · [Lean entry](../../../formal/SliceOscillations/Averages.lean)

The grid has 169 independent digits and contraction ratio $1/125$.
For each word $w$ of length $n$, undo its projected affine map at the
observed scalar value $y$. This produces a coordinate $t_w$ whether
or not the cylinder meets the line.

Two statistics behave differently. Write $q=125/169$ and let
$N_v$ be the projection of the attractor in direction $v$.
At almost every angle and offset, simultaneously for all bounded
intervals $I$,

$$
q^n\#\{w:t_w\in I\}\longrightarrow f_v(y)|I|.
$$

For actual hits the test set moves with the tail direction $v_n$.
If $B_n=q^n\#\{w:t_w\in N_{v_n}\}$, then
$\big|B_n-f_v(y)\,|N_{v_n}|\big|$ tends to zero in Cesàro mean at almost
every observation in the projected image. The empirical distribution
of $B_n/f_v(y)$ is the distribution of the projection length under
uniform angle. Along a single set of levels of natural density one
the normalized hit probabilities recover the conditional law,
uniformly over representatives chosen on the fibre.

If $v_{n_j}\to u$, the upper limit of $B_{n_j}$ is at most
$f_v(y)|N_u|$. In particular the peak factor $C$ in paper 194
satisfies $C\le\max_u|N_u|<14$. Its equality with the essential
supremum of the projection length remains open.

## Proof and verification

The Lean files are under [Averages](../../../formal/SliceOscillations/Averages).
The statements use angular length on $(0,\pi]$, with the second
half of the circle recovered by reflection in the paper.

| Part | Formal endpoint |
| --- | --- |
| Centered energy in the original digit space | [Energy.signed](../../../formal/SliceOscillations/Averages/Energy.lean) |
| Signed projection densities and their square norms | [ActualDensity.decay](../../../formal/SliceOscillations/Averages/ActualDensity.lean) |
| Finite widths at the contraction scale | [Windows.integrated](../../../formal/SliceOscillations/Averages/Windows.lean) |
| Displaced boxes and central runs | [Displaced.vanish](../../../formal/SliceOscillations/Averages/Displaced.lean), [SampleLimit.limit](../../../formal/SliceOscillations/Averages/SampleLimit.lean) |
| All closed intervals, one full set | [Intervals.all](../../../formal/SliceOscillations/Averages/Intervals.lean) |
| Any limiting tail direction | [Along.limit](../../../formal/SliceOscillations/Averages/Along.lean) |
| A direction of length at least $C$, and $C\le 12\sqrt2/(1-1/125)$ | [Peaks.sharpened](../../../formal/SliceOscillations/Averages/Peaks.lean) |
| Stationary maximal inequality and the absolute Cesàro transfer principle | [Maximal.weak](../../../formal/SliceOscillations/Averages/Maximal.lean), [Transfer.cesaro](../../../formal/SliceOscillations/Averages/Transfer.lean) |

The application of the transfer principle to the conditional operator
and the reciprocal mark, the empirical law, the two representative
bounds in mean, the spatial version, and the positive-tolerance
corollary are proved in the paper. The numerical bound $14$ is
verified separately by exact integer and rational arithmetic.

With the parent library of paper 194 available, run from the repository root.

```sh
lake build +SliceOscillations.Averages
lake env lean -t0 -DwarningAsError=true papers/slice-oscillations/averages/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/slice-oscillations/averages/Audit.lean
lake env leanchecker -v \
  SliceOscillations.Averages.Shells SliceOscillations.Averages.Majorant \
  SliceOscillations.Averages.Centred SliceOscillations.Averages.Cancellation \
  SliceOscillations.Averages.Energy SliceOscillations.Averages.Tent \
  SliceOscillations.Averages.Angular SliceOscillations.Averages.Projection \
  SliceOscillations.Averages.Boxes SliceOscillations.Averages.Diffuse \
  SliceOscillations.Averages.AveragedEnergy SliceOscillations.Averages.ProjectedBoxes \
  SliceOscillations.Averages.Regularized SliceOscillations.Averages.Decay \
  SliceOscillations.Averages.SignedImage SliceOscillations.Averages.ActualDensity \
  SliceOscillations.Averages.FiniteKernel SliceOscillations.Averages.Windows \
  SliceOscillations.Averages.CentralRun SliceOscillations.Averages.Displaced \
  SliceOscillations.Averages.OffsetCount SliceOscillations.Averages.SampleLimit \
  SliceOscillations.Averages.Offsets SliceOscillations.Averages.Intervals \
  SliceOscillations.Averages.Disk SliceOscillations.Averages.Mesh \
  SliceOscillations.Averages.Along SliceOscillations.Averages.Peaks \
  SliceOscillations.Averages.Forward SliceOscillations.Averages.Envelope \
  SliceOscillations.Averages.Maximal SliceOscillations.Averages.Transfer \
  SliceOscillations.Averages
```

The companion has its own import root. Its proofs use the parent
library without changing the main paper or its reader statements.
[Audit.lean](Audit.lean) checks the axioms of every declaration in
the companion library.

## Finite checks

The default runs use Python 3.10 or newer with only the standard
library. Run from this directory with assertions enabled.

```sh
python3 upper.py | diff -u upper.txt -
python3 finite.py | diff -u finite.txt -
```

[upper.py](upper.py) covers the full slope interval by dyadic cells
and validates the strict upper bound for the infinite attractor.
It terminates at subdivision level 16. The optional
`python3 upper.py --numpy` path accelerates integer sorting and
produces the same [certificate summary](upper.txt).

[finite.py](finite.py) computes squared signed densities of finite
approximations, checks the ordered-pair calculation against a direct
sweep, and checks the reciprocal identity at projected overlaps.
The [exact table](finite.txt) uses fourteen discrete angles and a
bounded random tail. It does not estimate a Haar integral or prove
asymptotic decay.
