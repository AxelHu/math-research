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

## Supplement on three cyclic orders

[PDF](three-orders.pdf) · [TeX](three-orders.tex) · [Lean](../../standalone/four-xor/ThreeOrders.lean) · [Axiom queries](../../standalone/four-xor/ThreeOrdersAudit.lean) · [Example](../../standalone/four-xor/examples/three_orders.py)

The supplement uses one matrix over the field of four elements
and three cyclic orders, 4, 16 and 64. For even n at least 62
the questions have 24n bits and the commutator rank exceeds
3n/55. An explicit example at n = 2 has no perfect classical
strategy.

`ThreeOrders.constrained` bounds the dimension of an intertwiner
space using only eigenspaces defined over the ground field.
`ThreeOrders.dimensions` proves both dimension estimates used
in counting. The remainder of this variant is proved in the text.
The main theorem in the original Lean project uses four orders.

Typeset three-orders.tex three times with pdfLaTeX. From the
[Lean project](../../standalone/four-xor/) with dependencies
available, run the following commands in a POSIX shell.

~~~sh
lake env lean -o ThreeOrders.olean ThreeOrders.lean
lake env sh -c 'export LEAN_PATH="$PWD:$LEAN_PATH" && lean ThreeOrdersAudit.lean && leanchecker -v ThreeOrders'
python3 examples/three_orders.py
~~~

The last check uses standard-library Python 3.10+ with assertions
enabled. It tests the 48-bit example and a fixed sample of integral
maps. The general proof does not rely on this sample.
