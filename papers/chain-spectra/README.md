<!-- 209 combinatorics -->
# Chain cost spectra and ordinal derivatives

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ChainSpectra.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Finite checks](check_grids.py)

Assign positive summable weights to a countable poset. The closed spectrum of finite chain costs is the continuous image of the space of all chains. This extends the single optimal gap in [Finite determination of optimal chains](../chain-optima/) to the full spectrum.

- Taking the image commutes with every Cantor–Bendixson derivative. The strict right accumulation set stays fixed and consists exactly of the costs of infinite chains. Its closure is the perfect kernel.
- Two local criteria characterize maps preserving all derivatives on all closed hereditary subfamilies, or on all compact subrectangles. The second yields a pointwise formula for compact sumsets using the Hessenberg natural sum.
- Without infinite chains, an infinite poset has spectrum of order type $\omega^\alpha m+1$. Its last level comes from every chain of a finite order $Q$ on the surviving vertices. The induced ambient order $R$ may have additional comparisons.
- The paper gives an exact test for realizing $Q\subseteq R$ at prescribed rank $\alpha$, and a sharp vertex bound for automatic realization. For the positive Cantor normal form coefficients of $\alpha$, let $S$ be their sum and $M$ their maximum. Every pair on at most $S+1+\min(\lfloor S/2\rfloor,S-M)$ vertices works. One more vertex permits a counterexample.

## Verification

The proofs in Lean start with the [Boolean cube topology](../../formal/ChainSpectra/Cube.lean).

- The [local criterion](../../formal/ChainSpectra/Criterion.lean) is proved in both directions, including [signed and vector sums](../../formal/ChainSpectra/Signed.lean) for absolutely summable weights. The [kernel](../../formal/ChainSpectra/Perfect.lean) and [cost theorems](../../formal/ChainSpectra/Cost.lean) cover the image of every ordinal derivative, the finite-cost closure, strict right accumulation and the infinite-extension criterion.
- The [two-factor test](../../formal/ChainSpectra/RectangleCriterion.lean), [pointwise formula](../../formal/ChainSpectra/Rectangle.lean) and [sumset theorem](../../formal/ChainSpectra/Product.lean) use the recursive definition of natural sum. They allow arbitrary joint fibres.
- [Tail exchange](../../formal/ChainSpectra/Gluing.lean) gives [the last order](../../formal/ChainSpectra/Vertices.lean) and [all its chains](../../formal/ChainSpectra/LastOrder.lean) when a last nonempty level is specified.

The extension to boxes with any number of factors, the interval formulas, order type, realizations and sharp vertex threshold are manuscript results. The Python script checks finite instances of the last threshold independently of the proof.

~~~sh
lake build ChainSpectra
lake env lean -t0 -DwarningAsError=true papers/chain-spectra/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/chain-spectra/Audit.lean
lake env leanchecker -v ChainSpectra
lake env leanchecker --fresh -v ChainSpectra
python3 papers/chain-spectra/check_grids.py
~~~
