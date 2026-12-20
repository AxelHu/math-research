<!-- 260 geometry -->
# Low-order dimensions for holomorphic systems and the failure of stationary optimization

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/HolomorphicSpectra.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Finite checks](../../tools/check_holomorphic_spectra.py)

For orders $0<q<1$ put $c=q/(1-q)$. We allow arbitrary exact relations among holomorphic injections mapping a plane domain compactly into itself. The reference probabilities on spellings satisfy the uniform approximation by block probabilities in Section 1.

- When some periodic multiplier is nonreal, use cap $d=2$. On a regular invariant real analytic curve use $d=1$. The dimension is the supremum of $\min(d,R/\chi)-cJ/\chi$ over ergodic laws. Here $R$ counts exact map entropy, $J$ is relative entropy on spellings and $\chi$ is the Lyapunov exponent. Outside simultaneous affinity the maximum over stationary laws works as well. The remaining case of homotheties spanning the plane requires quotient terms.
- With a single cap, if stationary optimization ever overestimates the answer, it does so exactly for $0<c<u_*$, where the uncapped pressure root is nondifferentiable at $u_*$. Section 3 gives a necessary and sufficient condition and both endpoint slopes.
- Four plane similarities with dense rotations and an attractor with interior suffice for a strict gap all the way up to any prescribed order below one. A separate family in every dimension has an explicitly computed limiting gap function with peak $d/4$. The approximation error is $O(1/k)$ for fixed dimension and profile parameters, uniformly over orders and finite trial lengths. The number of maps grows with $k$ in this family. Optimality of $d/4$ among all systems is open in this work.

## What Lean proves

The library treats an arbitrary compact nonempty set of two real coordinates and a fixed cap. [Duality](../../formal/HolomorphicSpectra/Duality.lean) proves the stationary formula from uncapped pressure, including a limiting optimizer at infinite price. [Crossing](../../formal/HolomorphicSpectra/Crossing.lean) proves necessity of two contacts with a missing middle point. [Contact](../../formal/HolomorphicSpectra/Contact.lean) proves sufficiency and the exact interval. [Corner](../../formal/HolomorphicSpectra/Corner.lean) proves uniqueness of the maximizing parameter and failure of differentiability. [Envelope](../../formal/HolomorphicSpectra/Envelope.lean) and [Tails](../../formal/HolomorphicSpectra/Tails.lean) prove the two linear bounds and exact one-sided limits, with both constants positive.

[Profiles](../../formal/HolomorphicSpectra/Profiles.lean) computes the extrema of the limiting functions in Section 9, including the attained quarter-dimension value within that family. The passage from symbolic laws to compact rate pairs, the dimension formulas, the constructions and convergence estimates use the paper proofs.

[CriticalParameters](../../formal/HolomorphicSpectra/CriticalParameters.lean) proves the finite-error estimate at the end of Section 9. For fixed $0<r<d$ and $\lambda>0$, the threshold and constant are uniform over systems satisfying the displayed geometric bounds. A uniform error $\varepsilon$ on the two profiles and initial rate gives simultaneous $O(\varepsilon)$ bounds on the contact point, linear slope and both endpoint slopes. Supplying the hypotheses for the concrete systems in dimensions one and two remains part of the paper.

## Verification

Use Lean 4.29.0 with the repository dependencies. The Python checks use exact arithmetic and only the standard library. They test congruences in the four-map example, the explicit choice at $q_0=1/2$, and record recovery with noncommuting rotations in dimensions 3, 4, 6 and 9.

~~~sh
lake build HolomorphicSpectra
lake env lean -j1 -t0 -DwarningAsError=true papers/holomorphic-spectra/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/holomorphic-spectra/Audit.lean
lake env leanchecker -v HolomorphicSpectra
lake env leanchecker --fresh -v HolomorphicSpectra
python3 tools/check_holomorphic_spectra.py
~~~
