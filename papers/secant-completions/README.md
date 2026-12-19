<!-- 184 algebra -->
# Secant divisors and the last transverse degree for a plane curve of degree eleven

Preprint #184 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX source](paper.tex) · [Exact checks](../../tools/check_secant_completions.py)

Take $k\ge3$ ternary forms over an algebraically closed field of characteristic zero and use the ideal of the coefficients of the full Jacobian minors of size three. On the component with a quadratic pencil and a common factor of degree eleven, let $\mathfrak m$ denote the maximal ideal of a general transverse slice. For every binary outer degree $s\ge2$ we prove

$$
\mathfrak m^{40}\ne0,\qquad\mathfrak m^{41}=0 .
$$

The comparison in [preprint #182](../trace-reflection/paper.pdf) therefore holds in all degrees in this case. The Hilbert dimensions through degree 39 follow from its coefficient formula. The dimension of the nonzero layer in degree 40 remains open here.

## The count

On a smooth curve of genus $G\ge7a+5$ with Clifford index at least $2a+2$, a general divisor of degree $G-2a-1$ extends to a moving divisor of degree $G-a$ in exactly $\binom G{a+1}-\binom Ga$ ways. The completions give reduced fibers of base point free pencils. Section 2 verifies the count for these fixed curves. Its virtual value agrees with [Cotterill, equation (1.4)](https://arxiv.org/pdf/1004.0327#page=2).

A smooth plane curve of degree eleven has genus 45. For $a=2$ the residual series embeds the curve with degree 48 in projective four-space. Section 3 counts 13,200 collinear triples. A dimension bound for nets rules out four collinear points. Each triple therefore supplies three pairs which occur in no other triple. There are $39\,600$ distinct pairs, more than $\binom{281}{2}=39\,340$, so at least 282 distinct points occur. The pencil test of [preprint #180](../ninth-degree-traces/paper.pdf) forces a section of degree 85 on the test curve to vanish at all these points.

For the whole family $e=2d+7$ with $d\ge1$, let $a=\lfloor(e-3)/6\rfloor$ and $G=(e-1)(e-2)/2$. Here $e$ denotes the degree of the common factor and $d$ that of the inner pencil. The last nonzero transverse degree satisfies

$$
 G-(e-1)/2\le\tau\le G-1-\max\{\lceil e/4\rceil,2a+1\}.
$$

The term $2a+1$ is the general bound from Section 2. The sharper result for $e=11$ uses the additional incidence estimate of Section 3.

## Reproduction

With Python 3.10 or newer and pdfLaTeX with Latin Modern and microtype, run from the repository root

```sh
python3 -B tools/check_secant_completions.py
cd papers/secant-completions
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode paper.tex
done
```

The script checks the Segre number by a separate computation on the ordered product of the curve. Point and diagonal intersections are evaluated by merging equal coordinates and applying the self-intersection formula. It checks 26 instances of this calculation, then verifies the general arithmetic inequalities for 10,000 plane examples and the constants in the degree-eleven proof. The geometric arguments are in the paper.

## Verification

The [Lean library](../../formal/SecantCompletions.lean) contains the following proofs.
See the [independent statements](Statement.lean) and the
[namespace audit](Audit.lean) for their scope.

- [Incidence](../../formal/SecantCompletions/Incidence.lean) counts the
  distinct subsets of size $a$ contributed by sets of size $a+1$ whose
  pairwise intersections have fewer than $a$ elements. Applied to
  13,200 triples with no repeated pair, this gives the bound 282.
- [Pencils](../../formal/SecantCompletions/Pencils.lean) proves the
  marked count, numerical bounds used in the moving-divisor and net
  arguments, and the inequalities for the plane curves.

The manuscript proves the geometric inputs, including the secant count,
the absence of four collinear points, and the pencil and restriction
arguments. The script independently checks the numerical consequences.

~~~sh
lake build SecantCompletions
lake env lean -t0 -DwarningAsError=true papers/secant-completions/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/secant-completions/Audit.lean
lake env leanchecker -v SecantCompletions
lake env leanchecker --fresh -v SecantCompletions
~~~
