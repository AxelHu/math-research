<!-- 314 geometry -->
# Critical sums, flat endpoints and smooth realizations

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/FlatEndpoints.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $0<s<1$ and $t=1-s$. The first measure is Ahlfors $s$-regular on its compact support in the line. Along a sequence of scales $r\downarrow0$, the second measure has $O(r^{-t})$ disjoint pieces of diameter $O(r)$, up to a vanishing uncovered mass. Normalize each piece by its mass, translate and divide distances by $r$. The resulting probability is its profile. The limiting law of profiles weights each piece by its original mass.

## Results

- **Flat endpoints.** For the finite sums of exponentially flat densities in Theorem 1.1, every real $C^1$ observation of the product gives a singular law. The image has length zero if the second law dominates the restriction of $\mathcal H^t$ to the second set in the sense of absolute continuity. The proof separates opposite Fourier phases by fractal uncertainty. A second test uses ordinary finite convex hulls of total derivative jumps without uniform variation bounds.
- **One analytic density on $[0,1]$.** With both factors and the observation free to vary, a nonzero absolutely continuous part is possible exactly when the profile convolves to Haar measure on the circle with some $s$-regular probability. The sufficient direction allows any profile, including a singular one. One may take a smooth observation whose derivatives of every positive order agree with addition on the product, and bound the image density by $1+\eta$ for any fixed $\eta>0$. The construction can depend on $\eta$ and on the prescribed sequence of derivative bounds.
- **Fourier zeros and addition.** A circle factor forces at least $cNq^{-s/t}$ zeros among the first $N$ multiples of $q$ for $N\ge Cq^{s/t}$. Both powers are sharp. Section 8 constructs examples with ordinary addition and gives separate converses for complete frequency layers and for a fixed digital factor at aligned returns. The general smooth realization does not prescribe the first set or the addition map.

## Verification

The 14 modules including the root use Lean 4.29.0 and Mathlib. The reader file checks the interfaces of two independent parts of the proof.

- `FlatEndpoints.progression` starts from a compact null support and vanishing nonzero integer Fourier samples of the convolution. It proves positive lower density of zeros on each progression, via a missing arc, the complex transform and Jensen's formula at zero. The translated-disc argument giving the sharp uniform powers in Section 3 is a paper proof.
- `Codes.assign` takes the per-residue capacity inequality and assigns distinct low words for each coarse sum. It proves recoverability and the digit correction bound for any pair of complementary binary splits. `Block.ofCoarse` uses this construction. `Block.truncateAt` and `Block.sizes` handle varying radices and carries through any finite number of blocks. Given the product count bound and convergence of the truncated test averages, `Block.limit` proves the limiting inequality for each nonnegative continuous test, including the grid comparison by integration.

The extraction and analytic obstructions, the choice of coarse digits, all-scale regularity, the smooth extension and identification of the limiting test averages with those of the image measure are proved in the paper. The library does not assert the full geometric theorems.

From the repository root, run

```sh
lake build FlatEndpoints
lake env lean -t0 -DwarningAsError=true papers/flat-endpoints/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/flat-endpoints/Audit.lean
lake env leanchecker -v FlatEndpoints
lake env leanchecker -v --fresh FlatEndpoints
```

Run pdfLaTeX three times in this directory to resolve cross-references.
