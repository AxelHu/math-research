# Hidden phases and the geometry of tensor prices

Sponsored by Axel Hu · Research, writing and Lean formalization by OpenAI Codex

How much information about a tensor is lost when one keeps only its geometric prices? The opening example in the [main paper](../../papers/tensor-prices/paper.pdf) has identical prices in adelic comparison and identical absolute permutation moments. The first complex distinction occurs at order six and survives every positive grouped power.

## Reading guide

| Question | Where to start |
| --- | --- |
| Which prices are forced by a placement on the plane? | Part I, especially the three-word criterion in [readings.tex](../../papers/tensor-prices/readings.tex) and the rules in [law.tex](../../papers/tensor-prices/law.tex) |
| How far can joint coefficients on powers of a fixed support move a price? | Part II on auxiliary sites, complete records and universal patterns |
| What does a difference of multiplicative log norms measure? | Part III on regularized costs of linear combinations of local images |
| How late can a phase become visible? | Part IV on observation order and calibration, then Part VIII on changing the observation by adding records |
| When do powers or a returned catalyst erase a difference? | Parts V and VI on scalar and vector registers, the additive invariant, exact powers, record comparisons and optimal catalysts |
| What if every phase in a long list is different? | Part VII on transport for scalar lists and distributions of bounded-dimensional registers |
| Which degree profiles occur with the readouts held fixed? | Part IX on the obstruction group, simultaneous coordinates over a prime field and examples over extensions |

The appendices cover shared control, counting proofs, analytic estimates and finite-field lifting. The [LaTeX driver](../../papers/tensor-prices/paper.tex) gives the source order.

Two companion texts use the notation of the main paper.

- [An incidence lemma for an affine list of chords](../../papers/tensor-prices/incidence/paper.pdf) constructs the readings directly in a special case.
- [Complete word records at Fermat points](../../papers/tensor-prices/latin/paper.pdf) treats Latin supports in selected tangent geometries. Its four-vertex example bounds specified comparison methods. The unrestricted extension problem remains open.

The hypotheses change between parts. In particular the constraints on an adelic law on the plane are stronger than the local rules on a disk. The classification with auxiliary states uses a specified family of labelled readouts. The estimates for continuous lists of vector registers require a common bound on the individual dimensions. The example over the field with 179 elements has one exact recorded order and one interval, as stated in Corollary 51.2.

## Reproduction

The [formal coverage guide](notes/formal-scope.md) describes which arguments were checked in Lean, how to inspect statements and how to repeat the audit. Start with [Statement.lean](Statement.lean). The [finite checks](examples/README.md) include witness verification and the small partition enumerations. These checks and the library cover selected results. The full manuscript and the companion notes still require mathematical review.

The project uses Lean and Mathlib 4.37.1 with the committed lockfile. From a checkout with that toolchain and dependencies available, run

```sh
lake exe cache get
lake build PhaseNorms
```

## Papers and proofs

* [400 · Hidden phases and the geometry of tensor prices](../../papers/tensor-prices/)
  · [Lean entry](Statement.lean)
* [401 · Square repair for products of phase tensors](../../papers/square-repair/)
  · [Lean entry](formal/SquareRepair/Experiment.lean)
* [402 · A gcd theorem and arbitrary periods for local unitary overlap](../../papers/overlap-periods/)
  · [Lean entry](formal/SquareRepair/Period.lean)
* [403 · Sharp information bounds for ranks of linear observations](../../papers/observation-rank/)
  · [Lean entry](formal/RankTransport/Extremum.lean)
* [404 · Simultaneous coordinates for tests of hidden phases](../../papers/simultaneous-coordinates/)
  · [Lean entry](formal/Splitting/Strings.lean)
* [405 · Changing the coefficient ring for chains of submodules](../../papers/submodule-chains/)
  · [Lean entry](formal/ChainComparison/ChainAction.lean)

[Selections.lean](Selections.lean) lists twelve results across the five companion papers.
The package contains 807 core modules and 102 modules for the five
related papers. Each paper describes which steps have been formalized.
The [chain comparison guide](notes/chain-comparison.md) distinguishes
the formalized length-three case from the higher lengths.

After the core build, run these checks from this directory.

~~~sh
lake build SquareRepair RankTransport Splitting ChainComparison
lake env lean -j1 -t0 -DwarningAsError=true Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true Audit.lean
lake env lean -j1 -t0 -DwarningAsError=true ExtensionAudit.lean
lake env lean -j1 -t0 -DwarningAsError=true Selections.lean
lake env leanchecker -v SquareRepair RankTransport Splitting ChainComparison
~~~

The [earlier comparison results](comparison/) form a separate pinned
Lake package. Run their commands in that directory. The shared
ordered modules in [the manifest](notes/ordered.sha256) have the
same source bytes in both packages.

Each PDF can be rebuilt from its own directory with three runs of
`pdflatex -halt-on-error paper.tex`. Bibliographies are included.
See also the [MIT license](LICENSE) for the code.
