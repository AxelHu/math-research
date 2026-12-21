<!-- 318 algebra -->
# Completely split rational maps in small characteristic

AxelHu, with Codex · Preprint 318 · [PDF](paper.pdf) · [TeX](paper.tex)

Let s ≥ 3 be a prime power and let q be an odd power of s. We consider rational maps over an algebraic closure of the ground field, of degree h = (q + 1)/(s + 1), taking exactly s + 1 values on the projective line over the field of order q.

* Theorem 1.1 shows that the target values form a projective subline of order s.
* Theorem 1.2 shows that in a cubic extension all the maps are projectively equivalent to the power map of degree h.
* Corollary 8.4 constructs non-Galois maps for every odd composite extension degree and the same target size. Section 8 also computes geometric monodromy for the underlying family of twists.
* The general classification in prime extension degrees greater than three remains open in this work.

All changes of coordinates in these statements are geometric. The cyclic deck group in the cubic case descends to the ground field.

## Verification

Both Python checks use only the standard library. Run from the repository root with Python 3.8 or later and assertions enabled.

```sh
python3 -B tools/check_quotients.py
python3 -B tools/check_quotient_fibers.py
```

[check_quotients.py](../../tools/check_quotients.py) verifies the small projective matrix groups used in Section 7. [check_quotient_fibers.py](../../tools/check_quotient_fibers.py) generates permutations, reconstructs the quotient maps, checks the full critical divisors over the quadratic extensions, and tests the pullbacks of the target forms. The latter script is an independent check of calculations that are also proved in the manuscript.

| Characteristic | Group order | Branch indices | Branch values | First full interpolation degree |
| ---: | ---: | --- | --- | ---: |
| 11 | 12 | 2, 3, 3 | 0, 2i, −2i | 3 |
| 23 | 24 | 2, 3, 4 | −1, 5, 9 | 5 |
| 59 | 60 | 2, 3, 5 | −2, 11, −3 | 6 |

Here i² = −1. The last column concerns the actual finite matrix configurations. Lemma 6.2 uses a uniform bound that suffices for all signatures.

To typeset the paper, run the following twice from the root.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
  -output-directory=papers/small-characteristic papers/small-characteristic/paper.tex
```

## Lean scope

The root module [SmallCharacteristic.lean](../../formal/SmallCharacteristic.lean) imports the formal development. The [proof map](#lean-proof-map) below explains the inputs to each theorem and how they match the paper.

The main formal result is `SmallCharacteristic.Inverse.cubic_fiber_values`. It proves the power decomposition from the projective values in a fixed subline coordinate. No critical points, Wronskian assumptions or inverse matrix identities are inputs. The proof accommodates a critical point at infinity without moving the source by a fractional linear transformation.

The Lean development also proves the arithmetic classification of the four signatures, the matrix-orbit interpolation and trace pairing used in Lemma 6.2, and the finite matrix certificate computations in Section 7. The geometry that forces an arbitrary target to be a subline, the deck group and descent arguments, and the monodromy calculations are supplied in the paper. They are outside the formal claims.

Using Lean 4.29.0 and the pinned mathlib, run the following from the repository root.

```sh
lake build SmallCharacteristic
lake env lean -j1 -t0 -DwarningAsError=true papers/small-characteristic/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/small-characteristic/Audit.lean
lake env leanchecker -v SmallCharacteristic
```

[Statement.lean](Statement.lean) restates the principal formal conclusions. [Audit.lean](Audit.lean) checks every declaration in all 20 modules, including the root import. This includes transitive axiom dependencies.

## Literature and overlap

Section 1 distinguishes the completely split projective problem from small-value-set rational functions with size restrictions and the classification of minimal value set polynomials on the affine line. The elementary fiber-product bound and the quadratic-composition example over the field with 343 elements also appear in [preprint 309](../high-degree/). Both are proved here.

## Lean proof map

All names below have the prefix `SmallCharacteristic.`. The mathematical input and conclusion of the main result can be read without using any other module interface.

### Cubic rigidity in subline coordinates

[Inverse.cubic_fiber_values](../../formal/SmallCharacteristic/FiberValues.lean) works over an infinite algebraically closed field K of exponential characteristic p, with its perfect-ring instance, and a finite field F embedded in K. For s = pᵃ ≥ 3 assume |F| = s³ and set h = 1 + s(s − 1). The inputs are two coprime polynomials A and B over K of maximum degree h satisfying

- A(t)^{s+1} = B(t)^{s+1} for every embedded element t of F,
- [Xʰ]A and [Xʰ]B have equal (s + 1)-st powers.

These are precisely the affine and infinite value conditions in the target coordinate in which the subline is the set of (s + 1)-st roots of unity. The conclusion produces a point u and a second form L, either 1 (representing the homogeneous factor at infinity) or X − v for a distinct v. It gives constants b,c,e,f such that

```text
A = b (X − u)^h + c L^h
B = e (X − u)^h + f L^h
b f − e c ≠ 0.
```

Thus the two projective changes are visible as invertible linear combinations. Selecting this target coordinate, and proving that it exists for each completely split map, are separate geometric steps in the manuscript.

#### Polynomial proof

1. `FiberValues` uses degree cancellation at infinity and finite interpolation to get A^{s+1} − B^{s+1} = λ(X^{s³} − X), with λ nonzero by coprimality. `PowerMap` derives a nonzero Wronskian and reduces to the simultaneous equations in Section 4.
2. `Sparse` proves low Hasse vanishing of s-th powers and detects residues modulo s through the Hasse derivative of order n mod s. `Extraction` applies the short-relation lemma to A^s,B^s. It constructs the two exponent classes explicitly, with degree bounds. `Subline` builds the matrix M and the vectors and proves the rank witnesses at every finite point and at the leading degree.
3. `Recurrence` proves the Hasse matrix recurrence after multiplying by D = det M. It includes the polynomial degree estimates and the two-term product rule. `Numerator` works in the polynomial ring with N = D^{s−1} adj(M). The identity NM = D^s I implies that N has zero Hasse derivatives in orders 2 through s−1. Since M⁻¹ = N / D^s, this is the polynomial form of the missing coefficients in Lemma 4.1.
4. `Chart` and `RootCount` obtain the local multiplicity congruence at zero and at any finite point via translation. In a chart with noncritical infinity, `Inverse.subline_critical_points` explicitly gives two Wronskian roots, each of order s(s−1).
5. `Infinity` removes the assumption about infinity. One adjugate entry has degree s−1. The corresponding leading term of N has degree (s−1)(deg D + 1), which must be 0 or 1 modulo s. The local congruences and this upper-degree restriction leave either two finite poles of multiplicity s−1 or one such pole and a point at infinity.
6. `Cubic` and `Normalized` include the argument in a chart placing the poles at zero and infinity. `Poles`, `SublinePower` and `Endpoints` also give an argument in the original coordinate. Write m=s−1, n=s². After multiplication by the adjugate, each component satisfies DF = U + XⁿV with U,V of degree at most m. At a finite zero u of D, reducing modulo (X−u)ᵐ makes U + uⁿ V a constant multiple of (X−u)ᵐ. With two finite zeros these identities determine F as a linear combination of the (n−m)-th powers of the two factors. With an infinite zero, translation and the coefficient gap give the same result. This equivalent argument avoids formalizing general projective changes of source.
7. `PowerMap` assembles the two endpoint cases and uses the nonzero Wronskian to prove independence of the two constant vectors. `Inverse.cubic_subline` exposes the input as a polynomial identity. `Inverse.cubic_fiber_values` uses only the value conditions stated above.

### Other parts

* [Signatures.from_fibers](../../formal/SmallCharacteristic/Signatures.lean) takes the tame-count bounds, the Riemann–Hurwitz count and the three multiplicity congruences as inputs. It derives the four signatures and the three least positive multiplicity formulas. It does not derive these input inequalities from a morphism of curves.
* [Interpolation.trace_vanish](../../formal/SmallCharacteristic/Interpolation.lean) treats a projectively distinct spanning configuration of d vectors in dimension r. Products of d−r+1 linear forms isolate every point. Vanishing moments for the coordinate monomials of that degree force every trace weight to vanish.
* [MatrixOrbit.orbit_trace](../../formal/SmallCharacteristic/MatrixOrbit.lean) specializes to d=π+1 and dimension four. Matrix representatives are taken in an eigenbasis for a nonidentity element. They are closed under multiplication up to scalar. Two witnesses ensure neither eigenline is fixed by the group. The proof derives the full matrix span, allows a subsequent linear isomorphism, and proves the trace-pairing implication for degree π−2. Tameness, the line-bundle calculation, and regularity of the global differential traces remain geometric inputs.
* [Quotients](../../formal/SmallCharacteristic/Quotients.lean) checks three explicit lists of determinant-one matrices using kernel reduction with `decide +kernel`. The Boolean certificates test the identity, a strictly earlier generating parent for every subsequent row, closure under the two left generators up to sign, the orbit of infinity, and exact element-order counts. Separate arithmetic lemmas convert cyclic stabilizer incidence counts to orbit counts. The interpretation as projective groups and the construction of the quotient maps are in Section 7. The certificate does not import the Python programs or use native decision procedures.

### Verification boundary

The Lean objects concern the polynomial theorem, numerical group certificates, and finite-dimensional or arithmetic implications listed here. In particular they do not assert that the general target subline theorem or all of Theorem 1.2 have been formalized. Proofs use standard mathlib dependencies. The audit permits only the usual `propext`, `Classical.choice`, and `Quot.sound` axioms.
