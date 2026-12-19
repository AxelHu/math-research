<!-- 188 algebra -->
# Frobenius determinants and the last transverse layer for a plane curve of degree eleven

AxelHu, with Codex · Preprint #188 · 19 December 2026

[Paper](paper.pdf) · [TeX source](paper.tex) · [Rank verifier](../../tools/check_eleven_rank.cpp) · [Arithmetic checks](../../tools/check_eleven_totals.py)

Theorem 1 gives the complete transverse Hilbert function for a quadratic inner pencil and a common factor of degree eleven, for every outer degree at least two and every number of outputs at least three. The remaining dimension is `H_40 = 1`. The generic multiplicity is `18790235519409189638234`.

Theorem 2 works for every smooth projective geometrically integral curve over a perfect field of characteristic two. It identifies the dual of a quotient of an exterior algebra, defined by determinants of the relative Frobenius direct image, with sections on a symmetric power twisted by the full discriminant. Proposition 3 compares it with square relations in characteristic zero.

## Reproduce the calculation

From the repository root, use a C++20 compiler and Python 3 with its standard library.

```sh
c++ -std=c++20 -O3 tools/check_eleven_rank.cpp -o check_eleven_rank
./check_eleven_rank > eleven.log
python3 tools/check_eleven_totals.py eleven.log
```

The rank verifier runs on one thread, rebuilds the relations from the curve equation, and uses no external data files. It prints the four lower-degree counts followed by one certificate for each of 55 orbits. For a quick check of just the exceptional representative, run `./check_eleven_rank 45 46`. The optional arguments select representatives in a half-open interval. Only a complete log can be passed to the Python checker.

Each certificate line gives the representative, its partner, the starting number of independent rows, the number of further pivots after projection, their sum, and the distance to a stopping target. A two-element orbit contributes twice the sum. The stopping targets and the fixed stream used to assign free vectors affect the cost of finding the certificate. The lower bound counts independent rows actually obtained.

A complete run ends with

```text
Squarefree lower bound 42910988
Rank lower bound on the two arrows 1221758
Upper bound on H_40 1
```

The Python checker independently expands the integer square rows, checks the orbit counts, computes the fixed-point trace using integer arithmetic and sums the Hilbert function. Without a log it uses the recorded pivot counts, which allows a quick check of the numerical deductions. The C++ program is needed to reproduce those pivots.

## Dependencies

- [Pencil components, #174](../pencil-components/paper.pdf) and [plane traces, #178](../plane-traces/paper.pdf) give the component and transverse setup.
- [Evaluation determinants, #180](../ninth-degree-traces/paper.pdf) and [reflection, #182](../trace-reflection/paper.pdf) supply positivity, comparison with the actual transverse ring, and the marked restrictions.
- [Secant divisors, #184](../secant-completions/paper.pdf) gives the cutoff at degree 40.

The rank argument applies the characteristic-zero comparison at a general plane curve. The matrix is built at a special smooth curve, where only the square algebra is needed. The calculation makes no assertion about transverse dimensions of a Jacobian scheme in characteristic two.

## Verification

The [Lean library](../../formal/BinaryTransverse.lean) contains the following proofs.
See the [independent statements](Statement.lean) and the
[namespace audit](Audit.lean) for their scope.

- [Local Frobenius calculation](../../formal/BinaryTransverse/Frobenius.lean)
  gives the determinant in the product, the first diagonal coefficient
  on a square-zero infinitesimal thickening, and the local discriminant
  in characteristic two.
- [Rank compression](../../formal/BinaryTransverse/Compression.lean)
  combines an independent family in the kernel with a second family
  whose images are independent. No injectivity on a complement is needed.
- [Block bounds](../../formal/BinaryTransverse/Blocks.lean) checks the
  involution, the recorded lower-bound sum over all 99 labels, the
  fixed label in residue class one modulo eleven and the implication
  from total equality to equality in each block. It gives a parity
  test locating the nullity under the fixed-point calculation.
- [Series](../../formal/BinaryTransverse/Series.lean) computes the
  first forty layers using generalized binomial coefficients, including
  negative exponents. [Length](../../formal/BinaryTransverse/Length.lean)
  combines the series with the bounds to obtain the last dimension
  and the total multiplicity.

The proof of the geometric comparison and the fixed-point trace is
in the paper. The two programs verify the concrete pivot counts and
trace arithmetic. The Lean implications take those inputs explicitly.

~~~sh
lake build BinaryTransverse
lake env lean -t0 -DwarningAsError=true papers/binary-transverse/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/binary-transverse/Audit.lean
lake env leanchecker -v BinaryTransverse
lake env leanchecker --fresh -v BinaryTransverse
~~~
