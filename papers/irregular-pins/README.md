<!-- 273 geometry -->
# Pinned distances for irregular measures and a strict improvement in higher dimensions

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/IrregularPins.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For every d ≥ 3 the threshold d(d+1)/(2d+1) may be lowered by a positive amount depending only on d. If the independent source and pin have lower local dimensions at least this reduced threshold almost everywhere, then the distance law is absolutely continuous at almost every sampled pin. Both local dimensions may oscillate.

More generally fix q = min(s,t) < d − 1 and s + ((d − 1)t + q)/(d + 1) = d. Theorem 1.3 permits a simultaneous decrease of s and t by a positive amount depending on this point. At an integer q an extra test for concentration near a plane is needed. Section 7 deals with this by listing the heavy planes and charging the cost of their indices to a spatial prefix. Section 8 gives a separate criterion using the mass profile of the pins.

At a persistent positive rank, a comparison using the Hessian of distance bounds the number of simultaneous angular and radial choices. At rank zero one angular step may cost two additional radial steps. The proof then examines a pin cell at half depth. Either the cell is recovered from the direction at low entropy cost or a rescaled tube count gains angular entropy.

## Verification

The [Lean sources](../../formal/IrregularPins/) depend on [PairedEntropy](../pinned-marginals/) and its predecessors. The entry `IrregularPins.Persist.strict_persistent` proves a uniform exponential estimate for the finite model on the nonintegral part of the critical surface. It uses candidate tubes, posterior masses, inclusion relations, geometric count bounds and quantitative hypotheses on the endpoint and angular information. The proof chooses a width with persistent rank, bounds the total omission, combines the conditional entropy costs in both branches and takes the large-scale limit. Information in this model is measured in nats.

The numerical part has the separate import `IrregularPins.SharpProfiles`. The theorem `SharpProfiles.optimum_formula` evaluates the optimum of the profile functional. Its optimality concerns that functional alone.

The paper supplies the continuous change of law, the geometric counting bounds, the radial projection and incidence arguments, the treatment of integer q, and the passage from signed frequency bands to absolute continuity. The main Borel measure theorem is not formalized end to end.

From the repository root, run

```sh
lake build IrregularPins
lake env lean -t0 -DwarningAsError=true papers/irregular-pins/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/irregular-pins/Audit.lean
lake env leanchecker -v IrregularPins
lake env leanchecker -v --fresh IrregularPins
```

Run pdfLaTeX three times in the paper directory to resolve cross-references.
