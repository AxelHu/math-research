<!-- 175 geometry -->
# Critical tube estimates and the cost of combining scales

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/CriticalTubes.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a finite self-affine probability and a compact stable family of observations, put $v=d_q$ for the minimum projected Rényi dimension at $1<q<\infty$ and $a=q-1$. Let $A_n$ be the least possible negative $a$-moment of a density controlling every allowed tube of radius $e^{-n}$ at exponent $v$. The problem is to use **one density at every scale**, allowing different observations, centers and small Lipschitz perturbations.

If $v<d_1$, the cost on a set $I$ of scales, with a positive nondecreasing correction $g_n$ in the tube bound, is comparable to $\sum_{n\in I} A_n g_n^{-a}$. If the $A_n$ are bounded this holds for every positive correction. Thus the logarithmic power threshold is $1/(q-1)$, with strict inequality. Even disjoint assignments with one linear observation per scale incur at least linear cost for uncorrected finite intervals.

At equality of the two dimensions the cost may stay bounded. A test on exact fibers gives a criterion for addition versus taking the maximum, in terms of the information dimensions of the minimal invariant families. A version using cuts of a tree distinguishes minimal families from arbitrary invariant families. The paper includes examples with transient states and a separate obstruction for general measurable tests. The strict estimates used below the critical dimension come from [paper 167](../joint-cap/).

## Verification

The library proves an alternative to thinning the scales in Sections 3 and 4. For a finite nonempty set of natural numbers, suppose the nonnegative measurable integrable functions $Y_i$ satisfy $c\gamma_i\le\int Y_i\le\gamma_i$ and
$$
  \int\min(Y_i,Y_j)\le D r^{j-i}\gamma_i^u\gamma_j^v
  \qquad(i<j),
$$
where $0\le r<1$, $D,c,\gamma_i,u,v\ge0$ and $u+v=1$. Here $u,v$ are weights. The [selection theorem](../../formal/CriticalTubes/Selection.lean) gives a measurable partition $E_i$ and the explicit estimate
$$
   \sum_i\int_{E_i}Y_i\ \ge\
      \frac{c^2}{1+2Dr/(1-r)}\sum_i\gamma_i .
$$
It works on an arbitrary measure space. The diagonal bound comes from the definition of the one-scale supremum in both applications in the paper.

- [Energy](../../formal/CriticalTubes/Energy.lean) uses $(\sum_iY_i)^2\le M\sum_{i,j}\min(Y_i,Y_j)$ for every pointwise majorant $M\ge0$ and a scalar quadratic inequality.
- [Integration](../../formal/CriticalTubes/Integrated.lean) proves the lower bound from total overlap and bounds the latter from row and column sums of a kernel.
- [Winners](../../formal/CriticalTubes/Winner.lean) assigns every point to the least maximizing index and checks measurability, disjointness and coverage.
- [Geometric decay](../../formal/CriticalTubes/Decay.lean) sums each side by distance on arbitrary finite sets of scales. [Selection](../../formal/CriticalTubes/Selection.lean) includes the diagonal exactly once and combines the results.

For the density lower bound, use all the scales with weights proportional to $\gamma_i$ in the variational formula and bound the sum below by the winning term. For disjoint assignments, a cell of mass $h$ retains mass $h'$ on its winning set. With the corresponding cost weights $b$, Hölder gives
$$
 \sum b h^{q-1}h'\le
   \left(\sum b h^q\right)^{1-1/q}\left(\sum b (h')^q\right)^{1/q}.
$$
The left side equals the selected integral and the first sum on the right is at most $\sum_i\gamma_i$. This yields the desired lower bound up to a constant without passing to a residue class.

These last applications, the geometric overlap estimates, variational identity, density constructions, classification and examples are manuscript arguments. The Lean inputs are the displayed bounds on functions and overlaps.

~~~sh
lake build CriticalTubes
lake env lean -t0 -DwarningAsError=true papers/critical-tubes/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/critical-tubes/Audit.lean
lake env leanchecker -v CriticalTubes
lake env leanchecker --fresh -v CriticalTubes
~~~
