# Reading a critical self-affine law at one threshold

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](source.zip) · [Lean guide](lean/) · [Complete Lean source ZIP](lean-reproduction.zip)

Research preprint, 1 January 2027, 33 pages. This paper continues [Critical densities and the information in a self-affine point](../../publications/2612.12817/), published as [Hexagon Math 2612.12817v1](https://hexagonmath.org/2612.12817v1).

## What does one threshold reveal?

Sample uniformly from the region where a critical density exceeds a large threshold. For the centered lattice model in Theorem 1.1 the resulting distribution recovers the singular Bernoulli image, uniformly in the phase. The lattice span need not be known. Sections 5–6 and 9 explain how a slowly decaying component can be detected in a barycentre and how an average over nearby levels can remove it.

For a common linear part satisfying (7.1), Sections 7–8 identify a full-dimensional set of points with two addresses satisfying a prescribed joint almost sure condition. Choose the condition before discarding exceptional translations. The coincidence measure gives the leading spatial coefficient of the accumulated cap loss. The last two sections examine sharpness for abstract recurrences.

## Verification

The [recovery proof](lean/proof/) reaches the uniform single-threshold estimate from the matrix hypotheses and includes a finite packing argument. The [rare-step](lean/modes/) and [coincidence](lean/contact/) packages check selected estimates. The Hausdorff dimension arguments, the cancellation test, construction of the coincidence measure and quadratic asymptotics use the paper proofs.

The archive contains Lean 4.29.0 sources, a pinned Lake manifest, all 143 prerequisite modules, verification receipts and the 23 new modules. Follow the [reproduction instructions](lean/README.md). The sources under [lean](lean/) match the archive byte for byte.

Axel Hu sponsored the research. OpenAI Codex carried out the research, writing, formalization and checks. No human authorship is claimed.
