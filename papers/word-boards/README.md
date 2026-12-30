<!-- 373 algebra -->
# Deletion words, collision determinants and balanced fusion

[PDF, 15 pages](paper.pdf) · [TeX](paper.tex) · [Sections](word-boards/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/WordBoardsCollision.lean)

An integral basis for two colours gives the common factors of
evaluation minors for several colours. A collision in size eighteen
requires four replacements. A character test gives the three-factor
fusion character formula through size twenty-one.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean verifies the quadratic presentation, its integral basis over
a separated domain and base change including coincident roots, using
the monic polynomial and height lemmas from nos. 371–372. The transfer
to words, determinant comparison and representation-theoretic
criterion use the paper. The two finite computations are separate.

[Build and replay](../../standalone/llt-graphs/) · 15 modules in the lists below · 42 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [wb-quadratic](../../standalone/llt-graphs/checks/wb-quadratic-axioms.lean) | [List](../../standalone/llt-graphs/evidence/wb-quadratic-modules.list) | `CommutingLifts.WordBoards.Link.comp`, `CommutingLifts.WordBoards.pointwise_dvd`, `CommutingLifts.WordBoards.collision_rank` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/word_boards.py
python3 examples/word_character.py
~~~

Keep `word_boards.trace` beside the script. It records the integer elimination choices used in the corrected example.
