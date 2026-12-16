<!-- 132 algebra -->
# Linear projections of inversion on large subspaces of finite fields

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ReciprocalProjections.lean) · [Audit](Audit.lean)

- **Exact agreement.** If ratios in an input subspace generate the field and a linear projection of inversion agrees there with the reciprocal of an injective linear map, the maps come from a scaled field embedding above an explicit dimension threshold. For odd prime characteristic the strict threshold is sharp as a uniform statement.
- **Partial agreement.** Over arbitrary finite fields, allow affine inputs, an additive affine error and output maps of arbitrary rank. Above half the larger dimension there is an explicit codimension bound in unequal dimensions. For equal dimensions, off one scaled Frobenius graph there are exponentially few agreements over sufficiently large alphabets with fixed dimension margin. The output map is then controlled in rank distance in the high-agreement case.
- **Application.** In the unequal-dimension, fixed-margin setting, imposing a small linear number of bounded-degree trace conditions and appending that many bounded-degree trace coordinates still leaves common differences between two overlapping quadratic graphs. This applies to a specific construction; it is **not** a solution of Erdős problem 39.

The trace-test application requires sufficiently large alphabet and characteristic greater than both 3 and the degree bound; the geometric estimate itself does not.

## Verification

**Selected results, not an end-to-end proof.** The final rigidity step of Section 2 is checked for arbitrary fields. Given a generating set of ratios, an additive spanning family of tests for each generator, a nonzero additive operator satisfying those tests, and the reciprocal data, Lean constructs the field embedding and proves the scaling formulas. The production of the tests, dimension estimates, partial-agreement theorem and trace application are manuscript arguments.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build ReciprocalProjections
lake env leanchecker --fresh ReciprocalProjections
lake env lean -t0 -DwarningAsError=true papers/reciprocal-projections/Audit.lean
~~~
