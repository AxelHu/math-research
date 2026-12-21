<!-- 263 geometry -->
# Simultaneous dimensions of linear images of independent factors

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/JointImages.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

AxelHu, with Codex · Preprint 263 · December 2026

Given independent exact dimensional factors, one weighted orthonormal basis in each input space decides which upper bounds can hold simultaneously for a countable list of linear images. Each vector has weight between zero and one. In an output, add the weights of a maximum-weight independent subfamily of its images. The same choices work across the entire list, including the complementary dimensions of typical fibres in the construction.

## Reading guide

- Sections 2–4 prove the criterion, the entropy inequality with a dimension deficit and its local form. Proposition 3.3 bounds mass in consecutive ranges of scales. The remark after it spells out the within-cell hypothesis for a nonlinear test.
- Sections 5–7 construct common digit tables with arbitrarily prescribed real coefficients. Counting exact values controls conditional measures given the whole output. Separate Hausdorff and packing ceilings use successive runs of different weighted bases.
- Section 8 gives a pinned packing bound for arbitrary norms and sharpness at every ambient pin for any countable family of polyhedral norms. The examples dispense with rational dependence in [Altaf, Bushling and Wilson, p. 14](https://arxiv.org/pdf/2504.11660#page=14). At full dimension the distances can still have length zero.
- Section 9 bounds the number of pins seeing few distances. The bound for a set with $k$ positive distances has the exponent $d$ of [Swanepoel's conjecture](https://arxiv.org/abs/0712.0953), with a constant depending on $d$.
- Sections 10–11 compare controlling every pin on a finite set with counting distances up to radius $R$ anywhere in a fixed relatively dense set. The former involves a transcendence degree. The latter has an optimal integer growth exponent, with an explicit formula for algebraically independent directions. A fixed member of the family gives the lower bound at every sufficiently large radius.

## Lean coverage

The library `JointImages` proves the finite constructions of Section 5 and the countable choice of tables at the start of Section 6. Its namespace is `JointImages.Digits`.

| Entry | Conclusion |
| --- | --- |
| [`scalar_digits`](../../formal/JointImages/Digits/Scalar.lean) | For any finite list of real scalar forms, one $2^{-n}$-separated table in $[0,1]$ has at least $2^{(1-\epsilon)n}$ entries and at most $2^n$ exact values for each form, for all sufficiently large $n$. |
| [`vector_digits`](../../formal/JointImages/Digits/Vector.lean) | For columns of rank $r$ the uniform product law has at most $2^{nr}$ image points. The probability of any ball of radius $C2^{-n}$ is at most $K/|A|^r$ with $K$ fixed before $\epsilon$. |
| [`all_subtables`](../../formal/JointImages/Digits/Subtables.lean) | The same table works for all active subsets, including the empty one. |
| [`countable_menu`](../../formal/JointImages/Digits/Menu.lean) | A growing square of the two countable lists works with decreasing errors and ball constants at most $2^{\epsilon_n n}$. |

The entropy inequality, the infinite random construction and its disintegration, the dimension statements and the distance theorems are proved in the paper. They are outside this Lean library.

## Verification

From the repository root, using its pinned Lean toolchain, run

~~~sh
lake build JointImages
lake env lean -t0 -DwarningAsError=true papers/joint-images/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/joint-images/Audit.lean
lake env leanchecker -v JointImages
lake env leanchecker -v --fresh JointImages
~~~

The statement file prints the main signatures. The audit walks the declarations in the library and checks their axiom dependencies. Kernel replay covers the Lean files only.
