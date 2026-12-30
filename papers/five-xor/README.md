<!-- 409 additive -->
# Perfect XOR games on two binary coordinate systems

[PDF, 10 pages](paper.pdf) · [TeX](paper.tex) · [Examples](tools/examples.py)

Sponsored by Axel Hu. Research and writing by OpenAI Codex.

Both sides see a complete set of linear coordinates of a single
uniform binary vector. Questions are pairwise independent. With
four players, [the four-player classification](../four-xor/) forces
classical bias at least 1/8 in every perfect game of this form.
With three players on one side and two on the other, the classical
bias can decay exponentially even with a perfect stabilizer strategy.

The count in Section 4 excludes approximate invariance of a
single symplectic subspace under every block diagonal operator
whose sum with its adjoint is the identity. Section 5 characterizes
the zero-rank case and gives a twelve-qubit example.

## Verification
<!-- proof: manuscript -->

The proofs are in the manuscript. The example script checks
the twelve-dimensional obstruction and rank-one witness, the
phase identities on generators, the 4096 signs, and all 1024
eligible four-dimensional operators. These are finite checks,
independent of the asymptotic proof.

## Reproduction

Compile paper.tex three times with pdfLaTeX. With Python 3.10+
and assertions enabled run

~~~sh
python3 tools/examples.py
~~~
