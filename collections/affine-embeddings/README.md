# Line segments and affine images of self-similar sets

[PDF, 15 pages](paper.pdf) · [TeX](paper.tex) · [Lean sources and reproduction](proof/) · [Collections](../)

Under bounded clustering, the absence of a line segment in the target is equivalent to an arithmetic restriction on ratios of every nonconstant affine embedding.

This edition develops material from the numbered series (80, 82).
The manuscript and the proof supplement are dated 27 December 2026.

## Verification

The earlier libraries prove the segment criterion. Bridge.lean derives the strong separation case from bounded clustering and the absence of segments. Routes.lean checks the dependencies. The examples and literature discussion are in the manuscript.

Use the exact base revision linked in the [proof instructions](proof/README.md)
with Lean 4.29.0. The supplement includes the additional sources and
dependency checks. Run the [verification script](proof/verify.sh) from the
proof directory against the specified checkout.
