<!-- 199 probability -->
# Stochastic kernels commuting with pure death chains

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/DeathKernels.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For strictly increasing unbounded death rates $0=\lambda_0<\lambda_1<\cdots$, commutation at one positive time forces a stochastic matrix to be lower triangular. Its diagonal $a$ determines the matrix and is characterized by normalization and the signs of all divided differences on the rate grid.

If the inverse rates have divergent sum, the whole commutant consists of unique mixtures over time. When the sum converges, the representing law is instead the limiting row on the one-point compactification. Both representations preserve total variation distance with the supremum over rows on the matrix side.

We classify intertwinings into chains with entrance, continuous embeddings and stochastic roots, including roots outside the commutant. For a singular kernel, existence is decided by a finite convex hull test with the grid products as real inputs. Every finite set of nontrivial orders closed under taking divisors greater than one can occur, already for a rank-two kernel.

The quadratic example gives an inverse criterion from Legendre moments for the mixture class of [the Boolean mixing law](../boolean-mixing/). Reconstruction into the first $N+1$ components has exact minimax total variation error $(2N+3)^{-1-1/(2N+2)}$.

## Verification

- The [countable commutation identity](../../formal/DeathKernels/Stochastic.lean) and the [positive-time criterion](../../formal/DeathKernels/Commutant.lean) start with arbitrary stochastic matrices. The exponential Newton matrix has the [initial condition, semigroup and differential equation](../../formal/DeathKernels/Transition.lean) and [strictly positive entries on and below the diagonal](../../formal/DeathKernels/Positive.lean).
- [Adjacent links](../../formal/DeathKernels/Links.lean) give the finite positivity test and monotonicity of the full variation discrepancy.
- The library proves the [root criterion in the commutant](../../formal/DeathKernels/Walk.lean), [uniqueness for strictly decreasing diagonal and the root formula at positive time](../../formal/DeathKernels/RootStrict.lean), and [an explicit square with no commuting stochastic square root](../../formal/DeathKernels/Example.lean).

The integral representations, limiting distances, intertwinings, general plateau and singular root classifications, embedding theorem, approximation and results on densities are manuscript proofs. The library uses the matrix definition of the semigroup.

~~~sh
lake build DeathKernels
lake env lean -t0 -DwarningAsError=true papers/death-kernels/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/death-kernels/Audit.lean
lake env leanchecker -v DeathKernels
lake env leanchecker --fresh -v DeathKernels
~~~
