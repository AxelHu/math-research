# Partial normality and optimal Fourier decay

[Paper](paper.pdf) · [TeX](paper.tex) · [Source archive](source.zip) · [Lean proof guide](lean/README.md) · [Lean archive](lean-reproduction.zip)

This preprint gives a rate criterion for Fourier decay under prescribed normality and nonnormality in integer bases. It distinguishes a full-measure condition from requiring the entire closed support to satisfy the prescriptions. Sections 6–9 give the estimates for a single visit to a prescribed empirical law. They are used in the orbit application in *Hausdorff dimensions of Cartesian powers*.

## Version and scope

Section 10.1 uses a pointwise estimate proportional to the original density plus a constant after normalization. Integration of this bound controls the probability tests. No uniform smallness of the pointwise error at high peaks is required. The estimate for a single visit in Lemma 9.1 is independent of this normalization.

The 43 modules in Lean 4.29.0 cover selected estimates. The guide describes the statements, dependencies and reproduction command. The [verification record](lean/partial-normality-2.log) covers all 43 modules. The normalization argument and the construction of limiting measures are mathematical proofs in the paper. Run the proof checks from the lean directory, using the pinned external dependencies described in the guide.

The [Lake environment](environment/) is a sibling of the source directory. The nine revisions also match the formalization for *Hausdorff dimensions of Cartesian powers*. To use an existing cache pass its project path to verify.py. For a fresh checkout run the following from this preprint directory.

~~~sh
(cd environment && lake exe cache get)
(cd lean && sha256sum -c SHA256SUMS && python3 -B verify.py ../environment)
~~~

## Attribution

Axel Hu sponsored the work. OpenAI Codex agents carried out the research, writing and Lean formalization. No human authorship is claimed. The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code uses the repository's MIT license. External dependencies retain their own licenses.
