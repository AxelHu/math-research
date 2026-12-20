# A finite slope certificate for all Gaussian slices

[Paper](paper.pdf) · [TeX](paper.tex) · [Reader statements](Statement.lean) · [Axiom audit](Audit.lean) · [Lean entry](../../../formal/SliceOscillations/Certified.lean) · [Table reconstruction](verify_certificate.py)

This supplement to [Preprint 194](../paper.pdf) refines the
[narrow-strip estimates](../strips/paper.pdf). Its main device is an
integer certificate on a signed slope chart. All intervals are closed
and both representations at the seam are admissible.

## The bounds

Let $A_n(U)$ be the number of level-$n$ cylinders intersecting
the given line in the fixed subset $U$ of the plane. Put
$\lambda=15/4$, $\lambda_*=(1-10^{-6})\lambda$, $s=\log\lambda/\log125$
and $s_*=\log\lambda_*/\log125$. For every direction, offset, subset
and pair of nonnegative integers $n,k$,

$$
 A_n(U)\le A_{n+k}(U)\le
 \min(10\lambda^k,11\lambda_*^k)A_n(U).
$$

The subset need not be measurable. Distinct addresses remain distinct
at projected overlaps. The earlier factors $13$ and $52$ in one and
two steps also hold.

For either $(C,\rho,\alpha)=(10,\lambda,s)$ or
$(11,\lambda_*,s_*)$ and any $0<\delta\le R$, the part of the
slice in any closed $R$-ball has an internal cover by at most
$C\rho^2(R/\delta)^\alpha$ closed $\delta$-balls. The resulting
Assouad dimension bound is $s_*=0.273750819\ldots<s<11/40$.
Hausdorff measure is finite at exponent $s_*$ and zero at exponent
$s$ on all slices. The paper also gives a local Hausdorff bound
and inequalities for normalized counts, late records and angular
projection lengths. No optimality of the exponents is claimed.

## What the kernel checks

The [proof modules](../../../formal/SliceOscillations/Certified)
separate real geometry from a finite integer test. The file
[Data.lean](../../../formal/SliceOscillations/Certified/Data.lean)
contains a binary tree of 310 intervals. A leaf stores, in order,
the row cap, potential, row colours packed in base 13, circular and
refined width bounds, and the two endpoints of an image enclosure.
The denominator is 1,610,000.

The file [Check.lean](../../../formal/SliceOscillations/Certified/Check.lean)
proves acceptance by `decide +kernel`. The geometry and the weight
inequality follow from acceptance for any table, independently of how
its entries were found. In particular no call to Python occurs in
the Lean proof.

| Modules | Proof content |
| --- | --- |
| `Chart`, `Omission`, `Signed`, `Width` | Signed slope, first omitted digit, projected widths |
| `Lattice`, `Colour`, `Image` | Integer tests for width, proper colouring and image endpoints |
| `Tree`, `Data`, `Check`, `Dynamics` | Interval choices, concrete table and soundness of the transitions |
| `Perturb`, `Products`, `Exponent` | Divisibility at equality, telescoping and strict rate improvement |
| `Covers`, `Critical`, `Applications`, `Main` | Internal covers, critical measures, projection lengths and records |

From the repository root run

```sh
lake build +SliceOscillations.Certified
lake env lean -DwarningAsError=true papers/slice-oscillations/certified/Statement.lean
lake env lean -DwarningAsError=true papers/slice-oscillations/certified/Audit.lean
lake env leanchecker -v SliceOscillations.Certified.Chart \
  SliceOscillations.Certified.Omission \
  SliceOscillations.Certified.Signed \
  SliceOscillations.Certified.Width \
  SliceOscillations.Certified.Lattice \
  SliceOscillations.Certified.Colour \
  SliceOscillations.Certified.Image \
  SliceOscillations.Certified.Tree \
  SliceOscillations.Certified.Dynamics \
  SliceOscillations.Certified.Data \
  SliceOscillations.Certified.Check \
  SliceOscillations.Certified.Perturb \
  SliceOscillations.Certified.Products \
  SliceOscillations.Certified.Exponent \
  SliceOscillations.Certified.Covers \
  SliceOscillations.Certified.Critical \
  SliceOscillations.Certified.Applications \
  SliceOscillations.Certified.Main \
  SliceOscillations.Certified
```

## Reconstructing the certificate

The following commands run in the paper directory with Python 3.10 or
later. The script only needs the standard library. It starts from a
fixed list of 311 cuts and recomputes the colourings, strip widths,
successor intervals, potentials and table layout. Its independent
verification checks 619 successor comparisons, including 80 equalities
before the strict adjustment.

```sh
python3 verify_certificate.py --check ../../../formal/SliceOscillations/Certified/Data.lean
python3 verify_certificate.py --emit | cmp - ../../../formal/SliceOscillations/Certified/Data.lean
```

The SHA-256 of the reconstructed source with LF line endings is
`74737f17bbb2e850405ac2f0856389b935f478b4d3d4ae69b383654bf90f4086`.
