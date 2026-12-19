<!-- 183 probability -->
# One probability law for all Rényi orders and the geometry of flat observations

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/EntropyIncidence.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Two continuous readings $A,B$ of a compact metric space produce a finite incidence table at each grid scale. If the widest row meets $G$ columns, the same probability law maximizes $H_q(B)-H_q(A)$ at every order from zero to infinity. Its gain is $\log G$. The maximizing law may depend on the scale.

The paper asks how much gain one fixed law can see along a sequence of times. Through order one, unbounded row width suffices for unbounded gain. Above one the criterion counts only points where every neighborhood has uncountable $B$-image. There are separate answers for a prescribed moving endpoint, for a law chosen before all approaches to one, and for generic laws.

For a normalization $W\to\infty$ with $\log G=O(W)$, the optimal rate on a window $[0,Q(t)]$ is the larger of two quantities.

- The first is the rate for purely atomic $B$-images. It can be read from the maximum row width left after deleting columns. Every fraction of the one-time optimum is possible when $Q$ approaches one from below.
- The second uses compact sets on which all nonempty relatively open pieces have large row width along the same sequence of times. If this rate strictly dominates, attainment is equivalent to realization by one compact set. Along a maximizing sequence the normalized log mass ratio converges in mean. An example on a countable union of Cantor sets shows that the supremum need not be attained.

The geometric application continues [Smooth images of self-similar measures](../smooth-images/). It characterizes uniform disconnectedness by the existence of a flat scalar Gevrey reading that preserves grid entropies under a logarithmic change of time. The paper also treats high orders alone, one obstruction against all flat readings and the optimal regularity of factorizations between different Gevrey orders.

## Verification

The Lean library proves the finite-table results from real nonnegative masses, with zero entries excluded at order zero and a separate parameter for infinity.

- [The one-time theorem](../../formal/EntropyIncidence/Optimum.lean) gives a common optimizer and the matching upper bound for all orders from the permitted incidence table.
- [Three groups](../../formal/EntropyIncidence/Groups.lean) proves the lower estimate with loss $\log(9C^2)$ from the two group tables. [Moving intervals](../../formal/EntropyIncidence/Moving.lean) handles a subdistribution with a conditional mass bound, even when its labels overlap the rest of the law.
- [Packing and deletion](../../formal/EntropyIncidence/Deletion.lean) proves $M_b\le N_b\le GM_b$. [The information estimate](../../formal/EntropyIncidence/Estimate.lean) controls the positive and negative terms for every finite order through one. [The combined theorem](../../formal/EntropyIncidence/Packed.lean) chooses a maximum packing and minimum deletion simultaneously for all admissible laws.

The time limits, common-law constructions, equivalence of growth tests, genericity, equality cases and geometric applications are manuscript proofs.

~~~sh
lake build EntropyIncidence
lake env lean -t0 -DwarningAsError=true papers/entropy-incidence/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/entropy-incidence/Audit.lean
lake env leanchecker -v EntropyIncidence
lake env leanchecker --fresh -v EntropyIncidence
~~~
