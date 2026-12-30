# Comparing phases on doubled linear codes

Sponsored by Axel Hu · Research, writing and Lean formalization by OpenAI Codex

A labelled linear readout gives its symbol to two parties. The state
is a superposition over input words with one phase per word.
We study which pairs of states become equivalent under local unitaries
when each party can act jointly on several copies of its own system.

## Exact equivalence

For two quadratic phases over a prime field, the set of successful
positive copy numbers is empty, all even numbers, or all positive
integers. In particular, success at any positive number of copies gives
success at two. There is then an explicit nonzero catalyst for exact
one-copy conversion. The comparison allows different initial supports.
The source is supplied in the direct product of its connected components.
The target readouts are jointly injective. The parties retain their labels.

[Statement.lean](Statement.lean) collects the exact claims, including the
criterion for each positive number of copies. The comparison first aligns
the two codes by scalar changes at the individual sites. After alignment,
the local phase classes and the cross terms define a labelled graph.
Compatibility on even closed walks is needed at every order. At odd order
one also tests a square condition.

| Entry point | Purpose |
|---|---|
| [Unaligned](formal/PhaseRigidity/Unaligned.lean) | Recover the scalar alignment and prove the criterion for two supports. |
| [Orders](formal/PhaseRigidity/Orders.lean) | Classify the copy numbers and bound rank errors for an incompatible system. |
| [Results](formal/PhaseRigidity/Results.lean) | Construct a one-copy catalyst from a two-copy equivalence and exhibit short obstructions. |
| [Audit](Audit.lean) | Check declarations, their dependencies and transitive axioms. |

The rank bound takes approximate matrix identities as hypotheses.
The present formal results do not derive them from a lower bound on
overlap. They also do not assume that an arbitrary catalytic restriction
has been reduced to a local unitary equivalence.

## Ordered cancellation and phase tests

A separate question asks whether an arbitrary circle phase on a finite
support factors into functions of the individual readouts. A word consists
of successive pairs of input words. At each readout one writes the first
letter followed by the inverse of the second and reduces freely. If every
readout cancels, then a factorizable phase has product one on this word.

[OrderedPhases](formal/OrderedPhases/Results.lean) gives the exact integral
criterion for these tests to be complete, the least sufficient word length,
and a phase witnessing sharpness when the lattice is nonzero. This length
is separate from the number of lower central series layers one needs
to check. The finite-stage criterion is proved for general supports.

[OrderedTranslation](formal/OrderedTranslation/Consequences.lean) proves
lifting for every nonempty finite family of homomorphisms from a
finite input group to cyclic groups of prime order. The primes may vary
with the column, and symbols can be injectively relabelled. This
includes arbitrary linear readouts over the same prime field.
The proof also gives a [description of the derived image in each layer](formal/OrderedTranslation/Layer.lean)
and an [exact separation result](formal/OrderedTranslation/FramePort.lean).
On a frame of size \(m+1\) the values that a word can realize in one
direction while vanishing on the specified others form
\(P_{1+m(p-1)}\cap N\), where \(P_1=P\) is the ambient group.
For commutator words replace \(N\) by its derived subgroup.
The [sharp cutoff for odd primes](formal/OrderedTranslation/Threshold.lean)
uses zero-based indices in Lean.

[OrderedGluing](formal/OrderedGluing/Results.lean) constructs the couplings
used to bound joint correlations by a fixed positive power of the product
of individual optima. [OrderedFibers](formal/OrderedFibers/Alphabet.lean)
removes the separation assumption and allows an infinite ambient answer
alphabet. It suffices that the finite system admits ordered lifting and
that all input laws have a common positive lower bound on atom masses.
The number of inputs, their laws and their phases may vary. For a sequence
of such inputs, [the joint optima tend to zero](formal/OrderedFibers/Series.lean)
exactly when some individual optimum vanishes or the deficits from one
have divergent sum. Coincident answer tuples can give zero even for full
support.

[OrderedTransfer](formal/OrderedTransfer/Limits.lean) reduces the result
for varying laws to a single full-support reference law. A power bound
there, for arbitrary phases and block lengths, is equivalent to a joint
upper bound by the product of individual optima raised to the powers
\(c \tau_i\), where \(c>0\) is fixed and \(\tau_i\) is the atom
floor of law \(i\). There is no common positive floor in this formulation.
With a uniform reference and a common floor \(\tau>0\), one may take
[the exponent](formal/OrderedTransfer/Results.lean)
\(\theta \tau/(C+\theta \tau)\), where \(\theta\) is the reference power
and \(C=R\log R/(R-1)\) for \(R\) the square root of the number of
distinct answer tuples. Use \(C=1\) at \(R=1\).

For the specified six-column example the coefficient 1 in the exponent with a linear dependence on the atom
floor is [optimal](formal/OrderedGluing/Results.lean). More generally,
a [cyclic phase estimate](formal/OrderedGluing/CyclicOptimum.lean)
has sharp coefficient \((n^2-1)/(24n^2)\) after normalizing by the
input size. It requires two directions that both advance the cyclic
coordinate by one, with every readout killing at least one of them.

[Statement.lean](Statement.lean) combines these steps. It uses no
approximation or gluing hypotheses for the prime-order readouts.
The analytic estimates concern bounded scalar product tests. They
do not by themselves classify arbitrary tensor conversions.

## All probability laws, including zero masses

[OrderedFaces](formal/OrderedFaces/Single.lean) treats a finite row set
and a finite nonempty player set. Question alphabets can be infinite.
Call a set of rows a circuit when it supports a nonzero integer
incidence relation and every proper subset is independent. Then a
positive power works simultaneously for all laws and all phases if
and only if the following tests succeed separately on each circuit.

* Use the uniform law on that circuit, extended by zero to other rows.
* Choose any one of its rows. Only its phase varies. The other phases
  are one. The phases may vary independently from input to input.
* There must be one positive exponent for this test, valid at all
  block lengths. It may depend on the circuit.

The [integral generation argument](formal/OrderedFaces/Circuits.lean)
works inside every subset of rows. [The exact one-input deficit](formal/OrderedFaces/Energy.lean)
is half the least weighted squared chord error of a local factorization.
For finite alphabets, [the sum over circuits](formal/OrderedFaces/Profile.lean)
of their uniform deficits, each weighted by the circuit size times
the least mass on it, is comparable to the deficit at the original
law with constants depending only on the readouts. The proof builds
a correction in decreasing order of mass and never divides by an atom
weight. The final criterion allows repeated readout tuples.

## Reproduction

Use the pinned Lean and Mathlib 4.37.1. After installing the dependencies
run the following commands at the package root.

~~~sh
lake build PhaseDetection PhaseRigidity OrderedPhases OrderedTranslation OrderedGluing OrderedFibers OrderedTransfer OrderedFaces
lake env lean -DwarningAsError=true Statement.lean
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v PhaseDetection
lake env leanchecker -v PhaseRigidity
lake env leanchecker -v OrderedPhases
lake env leanchecker -v OrderedTranslation
lake env leanchecker -v OrderedGluing
lake env leanchecker -v OrderedFibers
lake env leanchecker -v OrderedTransfer
lake env leanchecker -v OrderedFaces
~~~

The small PhaseDetection library ports the eight source modules needed
from [preprint 303](https://github.com/AxelHu/math-research/tree/9c7be60e0c2b177d67a3ec2232af1a5a82657858/formal/PhaseDetection).
The original project uses Lean 4.29.0. This package includes those modules
under the same MIT license, with the import lists, divisibility interface
and proofs adapted for Lean 4.37.1. It does not require a checkout of
the original project.

## Ordered cancellation

[Paper](../../../papers/ordered-cancellation/) · [Statements](OrderedChecks.lean)

After building this package, run
`lake env lean -j1 -t0 -DwarningAsError=true OrderedChecks.lean`.
