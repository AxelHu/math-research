<!-- 353 algebra -->
# The first two truncations of local Weyl modules in type A

[PDF, 10 pages](paper.pdf) · [TeX](paper.tex) · [Sections](truncated-flags/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/TruncatedFlagsDetector.lean)

The first two truncations admit a direct description by transfers at
the outer columns. Two extra consecutive coefficients detect a quotient
missing from the extreme submodules. The last part gives a test by ballot
words for arbitrary truncation.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean verifies integer minor conditions and the consecutive coefficient
argument for the slots and cuts in Section 5. The realization in a wedge,
the transfer quotient and the general ballot bound have paper proofs.
The [ordered matching theorem](../paired-flags/) treats a larger range of
fusion identifications by different methods.

[Build and replay](../../standalone/llt-graphs/) · 5 modules in the lists below · 10 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [truncated-detection](../../standalone/llt-graphs/checks/truncated-detection-axioms.lean) | [List](../../standalone/llt-graphs/evidence/truncated-detection-modules.list) | `Row.bump_top`, `Cut.consecutive`, `Cut.Window.detect` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/truncated_characters.py 15
python3 examples/truncated_ballot.py 3 10
python3 examples/truncated_ballot.py 4 9
~~~

Shorter bounds are `9`, `3 6` and `4 6`. The ballot calculations compare a rank over a prime field with a combinatorial lower bound.
