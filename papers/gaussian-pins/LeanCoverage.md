# Formal statements and proof routes

The paper numbers its two main results Theorems 1 and 2. The Lean comments
refer to the same results as 1.1 and 1.2. All modules are under
[GaussianPins](../../formal/GaussianPins.lean). Each of the three extensions
can also be imported separately. Their public namespaces are unchanged.

| Entry module | Main statements | What is retained |
|---|---|---|
| [GaussianPins.ExactPins](../../formal/GaussianPins/ExactPins.lean) | `ExactPins.interval_matched`, `ExactPins.matched_rational_dimensions` | Prescribed inverse base and cardinality, normalized Hausdorff measures and the same residual set |
| [GaussianPins.OnePin](../../formal/GaussianPins/OnePin.lean) | `OnePin.exact_size_switches`, `OnePin.rational_switches` | Two changes of behaviour, each witnessed by systems differing at exactly one index |
| [GaussianPins.FibreCost](../../formal/GaussianPins/FibreCost.lean) | `FibreCost.majorant`, `FibreCost.critical_projection`, `FibreCost.interval_pair` | An integrated measurable majorant, critical-null slices and the interval of nonempty fibres |
| [GaussianPins.AllPairs](../../formal/GaussianPins/AllPairs.lean) | `FibreCost.exact_all_pairs`, `FibreCost.at_scale`, `FibreCost.rational_all_pairs` | All three pairs, uniform interval widths, singularity on both sides and critical estimates for all six systems |

## Theorem 2 and Section 7

The two pairs involving a single translation have separate witnesses.
Each `OnePin.Switch` fixes the ordering of the digit lists and requires
`OnePin.DiffersOnce`. The proofs find the first successful index in
a path of replacements, once for length and once for interior. No
identification of these indices is needed.

For the first pair, `ExactPins.Matched` by itself states interval inclusion
one direction at a time. `FibreCost.uniform_pair` returns to the rectangular
construction. It obtains a single positive lower bound for the widths of
intervals in the projected support and proves singularity of the first law
from its null projected image. `FibreCost.AllPairs` keeps the sets and laws
fixed throughout the proof, including the application of the slicing bound
to the second and third pairs. The final residual set is chosen before $n,M$.

For arbitrary sets the Lean growth bound uses the measure's outer value.
The paper's closed-set hypothesis gives the same bound by taking closures,
which preserve diameter. The slicing proof uses a measurable majorant and
requires no measurability assumption on the function assigning a Hausdorff
measure to each fibre. `FibreCost.Critical` gives vanishing critical measure
and an upper bound on dimension almost everywhere on the **line**.
`FibreCost.PositiveSlices` also gives nonemptiness almost everywhere on an
interval. Neither conclusion gives a strict bound below $s-1$ for dimension.

`ExactPins.window_nonempty` and `ExactPins.window_53` check the first
admissible base and its unique size. `ExactPins.scaled_window` gives the
criterion for a fixed fraction. `ExactPins.uniform_window` checks the least
common multiplier for these size inequalities. It gives no obstruction to
constructions outside this family.

## Theorem 1 and the original examples

The [standalone file](Statement.lean) retains `zero_length_169`,
`opposite_lengths` and `matched_approximation`, the last with the two
geometric witnesses expanded. The residual set is chosen before the target
and tolerance. [DarkDimensions](../../formal/GaussianPins/DarkDimensions.lean)
realizes every rational interior dimension for the null side alone.
[ThinLimit](../../formal/GaussianPins/ThinLimit.lean) proves density for the
paired construction by a different deterministic argument.

The lattice obstruction, residual recurrence, Fourier singularity, similarity
dimension formula, normalization of the laws and the interval recursion are
proved in Lean. For varying dimensions the following argument replaces the
probabilistic selection of rotations in Section 3. That selection lemma is
a paper proof.

1. Fix integers $0<a<b$. At scale $k$ set $m=5^{bk}$, $h=5^{ak}$ and $N=25m$. The common inverse complex base is $z=(3+4i)^{bk+2}$, with modulus $N$.
2. Each bank is a Gaussian-integer rectangle with coordinates in $[-m,m]\times[-h,h]$. For any direction choose one of the two small rational rotations from the explicit example, then choose the long axis (real or imaginary) whose projection has absolute coefficient at least $2/3$. Quarter turns preserve the fine-grid estimate. For $|t|\le m/2$, rounding along the long axis leaves a residual at most one. An existing fixed square of radius $5\cdot 10^9$ in the rectangle corrects this to at most $1/50 = (m/2)/N$. Thus the interval recurrence runs at every level.
3. Center the four rectangles at $(\pm2m,\pm2m)$. Since $2h\le m$, the bank centers are at least $4m$ apart and a rectangle has radius at most $m+h$. This gives strong separation. Clear the same fixed rational denominator on the bright side. The dark side keeps the unrotated, unscaled rectangles. Every digit of the dark system has norm at most $6m$, hence the lattice nullity bound applies. The common cardinal $M=4(2m+1)(2h+1)$ is coprime to five, so the existing singularity result applies on the bright side.
4. Both dimensions are exactly $\log M/\log N$, tending to $1+a/b$. The proof bounds $\log M$ between $\log(mh)$ and $\log(36mh)$ and quantifies the approximation explicitly. Density of rationals covers every target in $[1,2]$, including both endpoints. The realized dimension is strictly between them. A countable intersection makes the residual directions independent of all choices.
