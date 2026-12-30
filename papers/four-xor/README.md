<!-- 399 additive -->
# The four-player threshold for perfect XOR games with vanishing classical bias

[PDF, 17 pages](paper.pdf) · [TeX](paper.tex) · [Lean](../../standalone/four-xor/Statement.lean) · [Reproduction](../../standalone/four-xor/)

Any two players can recover the entire question tuple from their
independent questions. The games admit perfect quantum play, while
the best classical winning probability tends to one half. A second
rank invariant bounds the local dimension of every perfect strategy.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

[FourXor.separation](../../standalone/four-xor/formal/FourXor/Main.lean)
and [FourXor.arbitrarily_small](../../standalone/four-xor/formal/FourXor/Limit.lean)
give the finite construction and the limit. The spectral estimate in
Lean is for finite pure states with equal register sizes. The package
includes the inverse theorem with a [vendored PFR dependency](../../standalone/four-xor/vendor/pfr/).
The paper handles mixed states and infinite dimensions, uses the
known three-player theorem for minimality, and gives an explicit
implementation of the sign.

See the [sampler and integer tests](../../standalone/four-xor/examples/).
They check evaluation, without certifying the rank of a sampled game.

Run `pdflatex -halt-on-error paper.tex` three times in this directory.
