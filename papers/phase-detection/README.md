<!-- 3001 algebra -->
# Detecting and comparing quadratic phases by permutation moments

AxelHu, with Codex · Preprint 3001 · [PDF](paper.pdf) · [TeX](paper.tex)

Give each coordinate of a linear code over an odd prime field to two distinct labelled parties. Weight the words by a homogeneous quadratic phase. Which differences can a permutation of copies detect? How many copies distinguish two phases up to local unitaries?

## Results

* **One direction.** The polarization vanishes on disjoint supports exactly when every two-copy test agrees with the unphased state. For such a hidden phase, refine any detecting test by changing only the second permutations. At the same order, the new answer is a one-variable Gauss sum times the unphased answer. It separates the two nonzero square classes. An exposed phase is detected at two copies. On a connected configuration the two nonzero square classes of an exposed phase first separate at three.
* **Several directions.** Let $K$ be the largest first detecting order on hidden nonlocal forms, with empty maximum zero, and put $K_* = \max(K,3)$. On a connected configuration the complex moments through $2K_*+O(\log p)$ determine **any** quadratic form up to one common square multiplier and arbitrary local unit phases. Absolute values through $3K_*+O(\log p)$ determine it up to a common nonzero multiplier and the same local freedom. These conditions classify the odd and positive even grouped powers, respectively, under arbitrary local unitaries. Theorem 1.2 gives explicit bounds. For hidden inputs the comparison works component by component.
* **General linear position.** For $2d-1$ readouts of rank $d\ge 3$ with every $d$ independent, $K=3$. The local forms are the span of the readout squares. A fixed anchor and one initial partition suffice to select $\binom{d-1}{2}$ three-row tests detecting all nonlocal directions. Example 6.1 gives the signed values for ten parties.
* **Exact queries.** On an $h$-dimensional quotient, the optimal worst-case adaptive depth for projective identification by linear zero tests is $1+(h-1)(p-1)$ for $h\ge 1$, including the zero vector. Section 7 separates query count, width and number of copies. These are exact answers, with no sampling model.

The starting point is [Spectral reduction and hidden phases in doubled codes](https://github.com/AxelHu/entropy-and-tensors/tree/718c7450b1c71325da75f55ed386fa8d35541c4d/papers/spectral-residue). The tests here are local-unitary invariants on a fixed labelled support.

## Lean coverage

The [library](../../formal/PhaseDetection.lean) has 64 modules including its root. [Statement.lean](Statement.lean) restates the main results. The symbol `moment L Q π τ ψ a` denotes the normalized test on the scalar multiple $aQ$. `Grouped D L ψ R Q` uses square complex matrices with orthonormal columns and equality of all coefficients after their application to the grouped state for $R$, with target $Q$. A common normalization cancels. `Local.Products` allows arbitrary circle-valued functions.

| Modules | Verified scope |
|---|---|
| [Refinement](../../formal/PhaseDetection/Refinement.lean), RefinementDimension, Gauss, [Moments](../../formal/PhaseDetection/Moments.lean), Rank | Minimal support, cycles for the second matching, full linear parametrization, normalized rank identity, same-order refinement and comparison at a fixed first permutation. |
| TwoRows, TwoScale, RigidWords, ThreeRows, [Exposed](../../formal/PhaseDetection/Exposed.lean) | Two-row characterization, invariance under nonzero scaling for involutions, a three-row construction and sharp separation on an exposed line. |
| Local through [LocalComplex](../../formal/PhaseDetection/LocalComplex.lean) | Equivalence of the kernel of all balanced tables and the existence of arbitrary local unit factors. |
| Circuits, Glue modules, Mixing, MixingFamily, Reverse, Rotation, [Comparison](../../formal/PhaseDetection/Comparison.lean) | Connected readouts, binary scaling including shared rows, joining and reversing probes, finite linear combinations, explicit copy bounds and both multiplier criteria. |
| TensorContraction through [TensorClassification](../../formal/PhaseDetection/TensorClassification.lean) | Expansion of contractions, powers under grouping, invariance under local unitaries and explicit matrices realizing both converses. |
| [MDS](../../formal/PhaseDetection/MDS.lean) and its imports | The three-copy theorem over finite fields of odd characteristic, solution spaces before and after locking, exact moment ratios, the quotient basis and existence of an optimal list of exchange tests at a fixed anchor and partition. |
| AffineCover, SparseQueries, [AdaptiveSearch](../../formal/PhaseDetection/AdaptiveSearch.lean) | On an abstract vector space over a finite field, exact adaptive depth for linear zero tests and a nonadaptive lower bound counting tests in each direction. |

The formal comparison assumes a jointly injective family in connected rank at least two over an odd prime field. The hidden subspace is defined by the disjoint-support condition. The numerical cutoff via integer minors, the connection with placed-tensor prices, rank one and the passage to disconnected components, the particular triangular choice of exchanges in Proposition 6.2, the translation of the search model to a choice of basis, the complex query counts and the probabilistic upper bounds use manuscript proofs.

## Verification

Use the repository's pinned Lean and mathlib from the root.

```sh
lake build PhaseDetection
lake env lean -t0 -j1 -DwarningAsError=true papers/phase-detection/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/phase-detection/Audit.lean
lake env leanchecker -v PhaseDetection
python3 tools/check_phase_detection.py
```

The [audit](Audit.lean) checks the transitive axiom dependencies of all library declarations. The [finite check](../../tools/check_phase_detection.py) enumerates the $125^3$ ordered triples of input words in Example 6.1 and verifies both answers using integer counts and the fifth cyclotomic relation.
