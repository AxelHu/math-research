<!-- 145 additive -->
# Trace quotients of linear maps in dimension at least five

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/TraceSwitching.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $q$ be any prime power and $n\ge5$. If an $\mathbb F_q$-linear
map $L$ on $E=\mathbb F_{q^n}$ is not multiplication by an element
of $E$, then

$$
  x\longmapsto \operatorname{Tr}_{E/\mathbb F_q}(L(x)/x),
  \quad x\in E^\times
$$

takes every value in $\mathbb F_q$, each at least $q^{n-3}/7$ times.
In particular this gives a negative answer to
[Hou, Özbudak and Zhou, Question 3.7](https://arxiv.org/pdf/1406.1067#page=12).

For an $\mathbb F_q$-bilinear form $B$ and $\xi\ne0$, the product
$xy+\xi B(x,y)$ has no nontrivial zero divisors exactly when
$B(x,y)=\operatorname{Tr}(cxy)$ with $\operatorname{Tr}(\xi c)\ne-1$.
The change then just applies an invertible linear map to the output
of field multiplication.

## Verification

**Selected checks, not an end-to-end formalization.** The library proves
the signed carry costs and odd-base isolation criterion, the even-base
carry restrictions and two pattern tests, the exceptional dimension-five
carry calculation, the pure-power coefficient obstruction, the vanishing
of the alternative coefficient in non-prime ternary fields and the final
norm contradiction over the ternary base. It also checks the four-digit
exclusions in the fiber bound and the rank-one kernel test.

Lean also establishes unique Frobenius coordinates for all linear maps,
the ungrouped trace expansion and the missing-value power identity.
A missing cyclic coefficient interval gives the paper's fiber bound
by converting the indicator to a polynomial. The exact switching
classification and invertible output map are derived from the main
trace-quotient result in [BridgeStatement.lean](BridgeStatement.lean).
The characteristic-dependent coefficient extraction that proves the
main trace-quotient assertion remains a manuscript argument.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build TraceSwitching
lake env lean -t0 -DwarningAsError=true papers/trace-switching/BridgeStatement.lean
lake env lean -t0 -DwarningAsError=true papers/trace-switching/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/trace-switching/Audit.lean
lake env leanchecker -v TraceSwitching
~~~

The audit traverses dependencies of all declarations in the seven
local modules. To replay external imports as well, run
`lake env leanchecker --fresh -v TraceSwitching`.
