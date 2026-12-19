<!-- 177 geometry -->
# Smooth images of self-similar measures from their differentials

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SmoothImages.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $\mu$ be a self-similar probability with arbitrary overlaps in its affine span, $D=\dim\mu$, and put $d(x)=\dim(dF_x)_*\mu$. For smooth $F$, at the reading $F(x)$ of almost every source point the local dimension equals $d(x)$. The information dimension is its average. At each order $0\le q<1$ the dimension is instead the supremum over $x$ of $D_q((dF_x)_*\mu)$. A joint entropy region and a formula for mixed covers describe finite families of observations.

At finite smoothness $m>1$, the local dimensions are between $d(x)$ and $d(x)+(D-d(x))/m$. The upper bound is sharp. The corresponding low-order bound holds under strong separation but can fail with overlaps, already for planar examples at every order strictly between zero and one. For Gevrey maps the weighted entropy error is logarithmic. A flat scalar reading on a strongly separated set converts source time $(\sigma-1)\log t$ into target time $t$ with bounded entropy error, simultaneously for all source laws and all orders.

With commensurable durations and a uniformly bounded number of rotations at any one clock time, a conditional power estimate gives uniform linear control of the approach to order one for linear observations, together with two-sided stability under changes of the return law. The paper uses [linear image dimensions](../orbit-images/), [simultaneous tubes](../joint-cap/) and [return laws](../analytic-spectrum/).

## Verification

The Lean development proves the finite probability theorem underlying Sections 7 and 8. Given $N$ independent copies of a finite random variable with positive probabilities at least $e^{-A}$ and any label $S$ of the product, write $p_i=\Pr(S=i)>0$ on its support. Replace coordinate $k$ independently and denote the conditional probability of a new label $j$ given the old label $i$ by $R_{k,i,j}$. If $0<L<1/2$ and
$$
     \sum_j R_{k,i,j}^{1-2L}\le R
$$
for all $k,i$, then for $I=-\log p_S$ and all real $\lambda$,
$$
 \log\mathbb E\exp(\lambda(I-\mathbb E I))
       \le V\lambda^2,\qquad V=N\max(4R/L^2,A/L).
$$
[The product criterion](../../formal/SmoothImages/Criterion.lean) starts with the letter probabilities, a surjective label on words and the stated row bound. Only the finite alphabets of positive probabilities are used. The contents of the product distribution, resampling operation and label masses are explicit. The result is stated in exponential form.

- [Entropy as a convex functional](../../formal/SmoothImages/Functional.lean), [product weights](../../formal/SmoothImages/Product.lean) and [tensorization](../../formal/SmoothImages/Tensor.lean) prove the product inequality by induction.
- [Pair comparison](../../formal/SmoothImages/Resampling.lean) and [conditional charges](../../formal/SmoothImages/Charges.lean) bound the entropy of the exponential tilt using only positive changes in the statistic.
- [Fiber sums](../../formal/SmoothImages/Labels.lean), [joint probabilities](../../formal/SmoothImages/Joint.lean), [one edge](../../formal/SmoothImages/Edge.lean) and [row power sums](../../formal/SmoothImages/Rows.lean) reduce the estimate to the displayed conditional hypothesis.
- [The differential inequality](../../formal/SmoothImages/Herbst.lean) and [concentration](../../formal/SmoothImages/Concentration.lean) give the estimate for both signs. [Rényi bounds](../../formal/SmoothImages/Renyi.lean) include order zero and finite orders above one.
- [Entropy transport](../../formal/SmoothImages/Transport.lean) allows zeros in the changed law. For relative entropy $x$ it gives $|H(b)-H(p)+x|\le 2\sqrt{Vx}$, including $x=0$. [The envelope](../../formal/SmoothImages/Envelope.lean) proves the optimal scalar maximization for a cost budget and a weighted estimate for an arbitrary finite list.

The geometric results, the slicing and return constructions, the verification of the row bound for labeled Markov chains, the passage to limiting dimensions, and the examples are manuscript arguments. In particular the finite Lean theorem does not assume the claimed concentration inequality, and it does not formalize the dimension formulas.

~~~sh
lake build SmoothImages
lake env lean -t0 -DwarningAsError=true papers/smooth-images/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/smooth-images/Audit.lean
lake env leanchecker -v SmoothImages
lake env leanchecker --fresh -v SmoothImages
~~~
