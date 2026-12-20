<!-- 258 probability -->
# Two thin strips and sharp denominator bounds for circle multipliers

AxelHu, with Codex · Preprint 258 · [Paper](paper.pdf) · [TeX](paper.tex)

Let Q = aP + 1 with P, a ≥ 2. Write E for the integral of squared
distance from zero on the circle. We assume invariance under both
multiplications. All logarithms are natural.

## Results

For a probability concentrated on a layer of reduced denominator d > 1,
Theorem 1 gives two uniform estimates. The constants below are explicit.

| Multipliers | Assumptions | Lower bound on E |
| --- | --- | --- |
| a = 2, h = P + 1 | d does not divide h. Write d = eb where e divides a power of h and b is coprime to h. | 1 / (4 · 10¹² log(2b)) |
| a ≥ 3 | All d > 1 | min(1, log a / log(2d)) / (10¹² a²) |
| Multiplication by 2 and 3 | All d > 1, with b the prime-to-5 part of d | 1 / (4 · 10¹² log(2b)) |

The last row is Corollary 5, obtained using the pair 4 and 9.
The examples in Section 1 give sharp dependence on the parameters
in the first two rows along explicit families.

Theorem 4 concerns **arbitrary invariant Borel measures**. Take A = 1
for a = 2 and A = log a otherwise. Let N = ⌈10¹⁰ log(2D)/A⌉. Consider
the union of open ε-neighborhoods of all reduced fractions of orders
2 through D coprime to PQ and, for a = 2, also to P + 1. If

```text
Qᴺ ε ≤ min(1/(2(a+2)), 1/(2D²)),
```

the union has measure at most N times the mass at distance at least
1/(2(a+2)) from zero, hence at most 4(a+2)² N E. The escape times
depend on the denominator. Disjoint arcs at the terminal sites allow
one to sum the bounds without a factor of D.

The entropy application builds on [Preprint 240](../optimal-grids/paper.pdf).
For a sequence h → ∞ and P = h − 1, Q = 2h − 1, achieving the grid
entropy bound up to o(1) with R/h ≥ 1 + δ is equivalent to the existence
of invariant probabilities giving no mass to the h-division points and
satisfying E log h → 0. If such probabilities exist, for every fixed
positive B they give vanishing mass to the above neighborhoods with
D = ⌊hᴮ⌋. Control of the mass outside those neighborhoods remains open.
The paper also gives a consequence of a vanishing energy infimum
for a fixed pair. It does not classify nonatomic invariant probabilities.

## Verification

[TwoStrips](../../formal/TwoStrips.lean) imports the 35 proof modules.
[Statement.lean](Statement.lean) checks the exact signatures of the
main estimates and prints their axioms. [Audit.lean](Audit.lean) checks
all 36 library modules including the entry module.

| Paper argument | Lean modules and endpoints |
| --- | --- |
| Complementary minors, integral denominator, primitivity of shifted coefficient rows, Gram bounds, Mahler measure | `Complements`, `Recurrence`, `Gram`, `Mahler`, `ShiftMeasure`, `FiniteBound` prove `finite_log_bound`. |
| Simultaneous growth including repeated roots and explicit length | `RelatedRoots`, `Growth`, `Window` prove `joint_growth` and `no_long_pair`. |
| Heat equation, decay and integrality on both axes | `Heat`, `Lifts`, `Decay`, `LiftRecurrence`, `Heights`, `Transform`. |
| Minimum-cost polynomial, primitive divisors, nonsingular Hankel blocks | `Radical`, `Hankel`, `Minimal`, `ShortRelation`, `Cost`, `Obstruction` prove `no_good_strips`. |
| Invariance, grid primes, translation, site count, image and layer reduction | `OrbitLaw`, `Primary`, `Translation`, `PrimaryLaw`, `Charging`, `Area`, `Image`, `Layer`. |
| Theorem 1, Corollary 5 | `Energy`, `TwoThree` prove `OrbitLaw.critical_energy`, `OrbitLaw.contracting_energy`, `OrbitLaw.two_three_energy`. |
| Theorem 4 including the energy estimate | `Escape`, `RationalArcs`, `Capture` prove `neighborhood_measure` and `neighborhood_energy`. |

For a fixed order the sample space is finite. `OrbitLaw` permits any
finite set of real representatives with arbitrary nonnegative weights
summing to one. It records exact order and invariance for all periodic
real functions. The routine identification of a circle probability on a
finite layer with this model is made on paper. For the arbitrary-measure
estimate, the formal input is a Borel measure on the real line, tested
on periodic open sets. One may use the lift to [0,1). The integral is
the nonnegative extended-real integral and no finiteness is required.

[AtomFreeSeries](../../formal/TwoStrips/AtomFreeSeries.lean) proves the
probabilistic step of the last proposition. For jointly independent
measurable real summands with every point mass at most one half, almost
sure convergence of the ordered sums suffices. The limit and its image
modulo one have no atoms. The proof omits one unused coordinate in each
cylinder and approximates the level event by cylinders.

The choice of the independent variables from a vanishing infimum, the
bound on their atoms, convergence, invariance and weak approximation in
that proposition remain on paper, as do the example asymptotics,
preliminary prime removal, the projection corollary and entropy equivalence.
The exact Python checks below are separate.

## Reproduction

Use the repository's pinned toolchain and run from the repository root.

```sh
lake build TwoStrips
lake env lean -t0 -j1 -DwarningAsError=true papers/two-strips/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/two-strips/Audit.lean
set -- TwoStrips
for file in formal/TwoStrips/*.lean
do
  set -- "$@" "TwoStrips.$(basename "$file" .lean)"
done
lake env leanchecker -v "$@"
lake env leanchecker --fresh -v TwoStrips
python3 -B -O tools/check_two_strips.py
```

The audit permits only `propext`, `Classical.choice` and `Quot.sound`.
It distinguishes the compiler's recursive evaluation helper for the
total filter definition from dependencies used by proof declarations.
The [standard-library Python script](../../tools/check_two_strips.py)
checks 2,830 primary group cases, 1,254 complementary minors with
repeated roots and 189 sharp examples by integer or rational arithmetic.
