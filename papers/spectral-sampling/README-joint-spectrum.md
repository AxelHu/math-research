# Joint spectral measures from arithmetic returns and small block entropy

Addendum to [preprint #276](README.md) · [PDF](joint-spectrum.pdf) · [TeX](joint-spectrum.tex) · [Finite checks](../../tools/check_joint_spectrum.py)

This addendum concerns the joint maximal spectral type on the natural extension of a circle law invariant under doubling and tripling. In the [main paper](README.md) and in [preprint #286](../vertical-prediction/README.md) the direction of the estimates goes from eigenfunction approximation to entropy or prediction.

- Section 2 assumes arithmetically small Fourier defects and requires no ergodicity. At each occupied dyadic scale in the order of the joint group, a single finite group of rational frequencies works for all qualifying denominators. Infinitely many occupied scales force full maximal type on a zero-dimensional subgroup. There is also a version using the order along one fixed forward direction.
- Sections 3–4 take $\alpha=\liminf H(n)/\log n$ in nats. For a jointly ergodic law a full spectral set has Hausdorff dimension at most $\min(2,\alpha)$. When $\alpha<1$ a common family of rational grids works for every spectral vector. The positive mass estimate is for each fixed vector, and the limsup set has full maximal type. The torsion criterion for every joint eigenvalue uses **$\limsup H(n)/\log n<1/2$**.
- At $\alpha=0$ the common subgroup conclusion requires no ergodicity. These full-measure sets need not be closed, and a zero-dimensional set can carry continuous spectral measures.

Section 2 uses the concentration theorem of [preprint #224](../return-entropy/README.md). The entropy argument is independent of that theorem. It uses a random common shift to average over complete finite orbits, then a projection argument for the dimension range from one to two.

The standard-library script checks finite arithmetic and counting steps with integers and fractions. It tests common lattice generators, projections along single axes, character cancellation on finite orbits, truncation of the common time shift and the count of complete orbits for heavy cells. The script does not establish the spectral limits.

## Reproduction

From the repository root, use Python 3.10 or later and a standard TeX installation.

~~~sh
python3 -B -O tools/check_joint_spectrum.py
cd papers/spectral-sampling
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error joint-spectrum.tex; done
~~~

The addendum has a written proof and a finite check. The Lean coverage described in the [main paper's guide](README.md) applies to the main paper.
