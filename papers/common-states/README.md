<!-- 253 geometry -->
# Common states and exact overlaps for dependent similarities

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/CommonStates.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

See [Chapter 2](https://hexagonmath.org/pdf/2612.06322v1#page=19) of the [unified monograph](../../monographs/exact-overlaps/README.md) for quotients depending on a common state. The [Lean statement](../cut-overlaps/Compatibility.lean) and [proof guide](../cut-overlaps/Coverage.md#quotients-at-a-reverse-cut) give the dimension formula, state bounds and sharp examples for similarities.

Revision 2, December 2026. Let `p` be the stationary ergodic law of a finite-alphabet process, and let `q` be the independent product of its past and future marginals. Suppose `p ≪ q`. Theorem 1.1 computes the exact dimension of the point coded by an arbitrary family of contracting similarities. It also computes dimensions on quotients and in fibres. The alphabet may contain forbidden transitions and different words may induce exactly the same map.

A common state is a variable readable from either half of the process. The maximal such variable has only countably many positive states. A subspace may depend on the state provided each positive transition transports the next subspace to the current one. For every positive state $s$, take $V_s$ inside the direction of the affine span $L_s$ of the conditional point law. Compare the induced maps between the two endpoint quotients of these affine spans. The fixed projections in the theorem have invariant kernels. The dimension formula minimizes the sum of its dimension and the rate of entropy of the exact quotient map divided by the Lyapunov exponent. The entropy is conditional on the two endpoint states and uses the original word length.

* Section 2 proves that the assumption on the cut can be detected even after reweighting and arbitrary sample-dependent finite prefix changes. It also treats stationary mixtures and the return to a common state.
* Sections 3–9 prove the comparison of rotations, the entropy formula for possibly unbounded return words and its application to the original time.
* Sections 10–12 quantify the discrepancy from the minimum over ordinary invariant subspaces. They establish the sharp integer bound, its attainable cases and the critical weak second-moment tail constant of one quarter.

The [previous paper](../dependent-rotations/) treats the reverse direction of absolute continuity. Both questions concern the actual law at a single cut.

## Verification

The [Lean sources](../../formal/CommonStates/) construct the greatest common state for measurable observations without a separability assumption. They identify all common events modulo null sets and prove that conditioning on a positive state leaves two sides with trivial common events. They also establish preservation by separate observations, the dichotomy for countably many separate update rules and the version for two half-lines under an ergodic shift. The finite edit descriptions are pointwise. An almost sure edit is reduced to that case by using the original pair on the exceptional set.

The same library proves state-count bounds from moments and the essential supremum of the density. It proves the tail obstruction for infinitely many states and triviality below one fifth for the centred weak second moment. The [reader](Statement.lean) lists the theorem signatures. The audit checks every declaration of the library, including its imported local modules.

The geometric dimension theorem, return argument, compact group comparison, stationary mixtures and examples remain paper proofs. The Lean verification covers the common-state and density arguments described above.

From the repository root, run

```sh
lake build CommonStates
lake env lean -t0 -DwarningAsError=true papers/common-states/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/common-states/Audit.lean
lake env leanchecker -v CommonStates
lake env leanchecker -v --fresh CommonStates
```

Run pdfLaTeX from this directory, repeating for cross-references.
