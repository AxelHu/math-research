<!-- 178 algebra -->
# Moving curves and the generic multiplicity of ternary Jacobian components

Preprint #178 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX source](paper.tex) · [Exact checks](../../tools/check_plane_traces.py)

Work over an algebraically closed field of characteristic zero. The scheme is defined by all coefficients of the three by three minors of the full Jacobian of $k\ge3$ homogeneous ternary forms. Along the component with general tuple $gP(h_0,h_1)$, let $e\ge1$ be the common factor degree, $d\ge1$ the pencil degree and $s\ge2$ the outer degree.

For $e\le2d+6$ the normal quadratic relations give the whole transverse associated graded algebra. Write $G=(e-1)(e-2)/2$ for the plane genus and $r=e(2d+3)-G+1$. The generic length is $5^{\lfloor G/2\rfloor}$ times the Fibonacci number $F_r$ for even $G$ and the Lucas number $\mathcal L_r$ for odd $G$. The length is independent of $k$ and $s$ in the stated range.

## What changes at the boundary

Section 2 counts sections on symmetric powers. At $e=2d+6$ the last two layers have dimensions $2^G-1$ and $1$. The final dimension follows from the bicanonical system of a symmetric power birational to the Jacobian. Section 3 proves that only the earlier layers need to be free in a deformation. A five-variable example shows that this distinction can affect the next degree.

Section 4 constructs polynomial lifts by deforming the two affine charts of a curve through their transitions. The lifted curve may leave the locus of plane curves. Section 5 sums the Hilbert function and gives separate lower-degree and upper-degree results beyond the bound on $e$. A full multiplicity formula there remains open in this paper.

The argument uses [Pencils and nonreduced components of the rank-two Jacobian scheme](../pencil-components/paper.pdf) and extends the two-trace construction of [Elliptic traces and Lucas multiplicities for the rank-two Jacobian scheme](../elliptic-traces/paper.pdf). For the related complex section count see [Klevtsov and Zvonkine, equation (8)](https://arxiv.org/pdf/2105.00989).

## Reproduce the checks

Use Python 3.10 or newer with the standard library and pdfLaTeX with Latin Modern and microtype. From the repository root run

```sh
python3 -B tools/check_plane_traces.py
cd papers/plane-traces
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode paper.tex
done
```

The script verifies the point-restriction recurrence in genera 0 through 12 and compares the layer sum with the closed formula for 120 pairs $(d,e)$. It computes the three versions of the five-variable example by exact row operations. Finally it reduces plane monomials modulo the Fermat equation and computes ranks of the square relations over the rationals. The direct matrices cover $d=1$ and $4\le e\le9$ through degree three and the quartic curve through degree four. For $e=4$ the resulting prefix is `[1, 22, 207, 1086, 3471]`. These calculations test the formulas and sample algebras. The all-order lifting argument is given in the paper.

## Verification

The [Lean library](../../formal/PlaneTraces.lean) contains the following proofs.
See the [independent statements](Statement.lean) and the
[namespace audit](Audit.lean) for their scope.

- [Counting layers](../../formal/PlaneTraces/Length.lean) evaluates the
  shifted Pascal diagonals and the sum over the genus, including the
  two layers at the bicanonical boundary. It proves both parity formulas
  and the alternating coefficient in degree $G-1$.
- [Truncated substitution](../../formal/PlaneTraces/Layers.lean) compares
  the kernels on every graded layer through a specified degree in a
  commutative ring. A whole sequence of parameters can be perturbed by
  elements of the filtration ideal. Only the original sequence has to be
  regular on the strictly lower layers. The file also verifies the loss
  of both degree-four monomials in the example of Section 3.

The section counts, freeness from cohomological vanishing, construction
of the deformed pair, and lifting and slicing arguments are proved in
the manuscript.

~~~sh
lake build PlaneTraces
lake env lean -t0 -DwarningAsError=true papers/plane-traces/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/plane-traces/Audit.lean
lake env leanchecker -v PlaneTraces
lake env leanchecker --fresh -v PlaneTraces
~~~
