<!-- 344 probability -->
# Separate convexity of minimum product entropy on finite groups

[Paper](paper.pdf) · [Source](paper.tex) · [Covering proof](checks/replay.py) · [Lean library](../../formal/PrimeEntropy.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For independent discrete group elements, let $f_G(u,v)$ be the least possible entropy of their product at prescribed entropies $u,v$, using natural logarithms. The same infimum results from using lower bounds on the two input entropies.

**For a finite group, separate convexity holds exactly when its order is a power of two.** The theorem includes noncommutative groups. There is an absolute positive lower bound on the convexity defect over nontrivial finite groups of odd order.

## The fixed witnesses

Let $C_G(u)$ be the mean of $f_G(u-.04,u)$ and $f_G(u+.04,u)$. For any nontrivial discrete group with no elements of order two or three, we obtain the following bounds.

| Element of order five | $u$ | $f_G(u,u)$ at least | $C_G(u)$ strictly below |
| --- | ---: | ---: | ---: |
| Absent | 0.613613 | 0.919100 | 0.919018453 |
| Present | 0.570979 | 0.863600 | 0.863493000 |

This gives a reverse Jensen gap greater than 0.00008154 nats for every prime order at least five. The first row works also on the integers. In particular the global convexity deficit on prime cycles cannot converge to zero as proposed in [the prime-cycle conjecture](https://www.gokhanmergen.com/agentic-information-theory/hypotheses/discrete-epi-subgroup-coset-localization.html). The witnesses lie below one bit. The high-entropy approximation in [paper 342](../entropy-subgroups/README.md) concerns a different regime.

## Verification

### Computer-assisted proof

Run from the repository root using Python 3.10 or later and GCC with C++20, OpenMP and sanitizer support.

~~~sh
OMP_NUM_THREADS=4 python3 papers/prime-entropy/checks/replay.py
~~~

The script rebuilds the verifier in a temporary directory. The [endpoint calculation](checks/endpoints.py) uses rational bounds. At the middle the verifier covers continuous intervals, retaining a tail of arbitrary support and accounting for its conditional entropy. Every terminal decision uses directed integer bounds. Floating-point estimates only select among admissible tests and partitions. The reference run with GCC 13.3 covered 145,227,735 terminal boxes in seven configurations, with zero unresolved. A replay can use a different number of boxes.

- [fixed.hpp](checks/fixed.hpp) encloses logarithms and entropy. [law.hpp](checks/law.hpp) contains interval propagation and suffix minimization.
- [cap.hpp](checks/cap.hpp) handles a cap on individual masses. [shift.hpp](checks/shift.hpp) selects entropy bounds on shifted mixtures.
- [enclosure.hpp](checks/enclosure.hpp) combines the output prices, marginal entropy gains and collision charges. [verify.cpp](checks/verify.cpp) checks coverage and the target bounds.

### Lean scope

The Lean 4.29.0 library proves analytic ingredients of the covering argument. Its 15 new modules contain 208 declarations, including 184 theorem constants. The proofs use five earlier modules.

- [Edges](../../formal/PrimeEntropy/Shift/Edges.lean), [Adjacent](../../formal/PrimeEntropy/Tail/Adjacent.lean) and [Strengthening](../../formal/PrimeEntropy/Shift/Strengthening.lean) give the sorted-edge estimate and the full-support cyclic shift inequality. [Orbits](../../formal/PrimeEntropy/Shift/Orbits.lean) passes to multiple cycles.
- [Bounds](../../formal/PrimeEntropy/Tail/Bounds.lean), [Cap](../../formal/PrimeEntropy/Tail/Cap.lean), [Marginal](../../formal/PrimeEntropy/Tail/Marginal.lean) and [Allocation](../../formal/PrimeEntropy/Tail/Allocation.lean) give the collision, sharp cap, marginal and price inequalities.

The group classification and reduction to boxes are mathematical proofs in the paper. The integer covering computation is a separate part of the proof. The Lean library does not verify the programs or the full classification.

~~~sh
lake build PrimeEntropy
lake env lean -t0 -DwarningAsError=true papers/prime-entropy/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/prime-entropy/Audit.lean
lake env leanchecker -v PrimeEntropy
lake env leanchecker -v --fresh PrimeEntropy
~~~

To reproduce the PDF on the same TeX installation, run pdfLaTeX three times in this directory with `SOURCE_DATE_EPOCH=1797908400` and `TZ=UTC`.
