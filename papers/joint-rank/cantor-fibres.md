# Typical and prescribed fibres of Cantor products

AxelHu, with Codex · Supplement to Preprint 259 · December 2026

[Paper](cantor-fibres.pdf) · [TeX](cantor-fibres.tex) · [Original preprint](https://github.com/AxelHu/math-research/blob/01552aa05d63f57fafb71b359cffcf4592e02586/papers/joint-rank/paper.pdf)

This supplement treats two questions about nonlinear projections in [Banaji and Yu, Section 8, p. 50](https://arxiv.org/pdf/2606.09743v2#page=50). A geometric fibre is cut out of the actual support. It is defined at each output. A conditional probability is determined only almost everywhere, so the second theorem specifies one version simultaneously at every output in the image.

## A curved summand

Theorem 1.1 takes an $s$-Ahlfors regular law on the line and a strongly separated, equal-weight self-similar law of dimension $t$ with a common positive contraction. Suppose $S=s+t>3/2$. For $F(x,y)=A(x)+f(y)$ assume $A\in C^1$, $f\in C^2$, with $A'$ and $f'f''$ nonzero almost everywhere for their respective inputs.

The image law $\lambda$ is absolutely continuous. For $\lambda$-almost every output the conditional law has exact dimension $S-1$. Its support and the entire geometric fibre have that Hausdorff, packing, lower box and upper box dimension. The fibre has finite $(S-1)$-dimensional Hausdorff measure. The proof obtains an $L^2$ density on each localized piece. It does not require the whole density to be in $L^2$ or identify the two supports as sets. Example 1.3 includes two exceptional values and explains why replacing the support by a larger compact carrier can change the result.

## Smooth prescriptions

Fix the base-seven law with independent uniform digits $0,2,4$, its support $C$ and $t=\log 3/\log 7$. For any integer $m\ge1$, use the product of $m+1$ copies. Theorem 2.1 realizes any Borel distribution of pairs $0\le u\le v\le mt$ by a smooth real-valued submersion. For its specified conditional probabilities the lower and upper local dimensions are $(u,v)$ everywhere on each fibre. The fibre has Hausdorff and lower box dimensions $u$, packing and upper box dimensions $v$. Its conditional probability is nonatomic and has full fibre support even for $(u,v)=(0,0)$.

Additional pairs can be prescribed at any countable set of outputs of the form $e^a$ with $a\in C$. The image has local dimension $t$ at every point of its support and Fourier decay with exponent $(t-1/2)/2$. The strict derivative inequalities are $\partial_0F>0$ and $\partial_{00}F>0$ on the ambient space. All partial derivatives involving one of the other coordinates vanish on the product. The digit construction is adapted from Theorem 10.1 of the original preprint. The analytic estimate it uses is Lemma 1.2 of the supplement.

## Scope of verification

Both theorems have manuscript proofs. The original JointRank library concerns a finite-dimensional flag estimate. It does not formalize either theorem here. No new Lean claim is made.

The [finite checks](../../tools/check_cantor_fibres.py) use only Python's standard library. They test interval endpoints, scale choices, masks, report multiplicities, partial reports, floor counts and prefix priority. The Fourier integrals, dimensional limits and arbitrary probability laws require the proofs. See the [reference output](cantor-fibres-expected.txt).

From the repository root, run

~~~sh
python3 -B tools/check_cantor_fibres.py | cmp - papers/joint-rank/cantor-fibres-expected.txt
cd papers/joint-rank
for pass in 1 2 3; do pdflatex -no-shell-escape -halt-on-error cantor-fibres.tex; done
~~~
