<!-- 144 additive -->
# Rational trees on a Fermat quintic

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/QuinticTrees.lean) · [Audit](Audit.lean) · [Finite calculation](certificate)

The only geometrically integral curves of **geometric genus zero**, defined over the rationals and of degree at most 11 on x⁵ + y⁵ + z⁵ + w⁵ = 0 in projective space, are three lines pairing coordinates with opposite signs and a conic without real points. No rational point is assumed on the normalization. This is a statement about geometric genus, not the arithmetic-genus computation in [Degree bands](../prime-fermat).

A specialization to characteristic 11 can leave a cycle entirely made up of rational components. The proof uses the signed pole orders of transverse sections on a tree of maps. At multiple intersections it bounds their total by using the angular differential u dv − v du.

**Conditional counting application.** If the rational points of the surface are not Zariski dense, the number of primitive nontrivial equal sums of two fifth powers with positive roots at most B is O(B^(1/6)). The geometric theorem does not require this assumption. The paper does not rule out all nontrivial equal sums.

## Verification

**Selected parts, not end-to-end.** Lean proves the finite inequalities for the transverse and angular arguments, including the global bound with excesses and the terminal-cluster calculation, from their numerical hypotheses. It also verifies the polynomial transformations underlying the two nets in §3. The geometric arguments producing these hypotheses and the application to rational points are paper proofs. The finite search is a separate exact calculation, not a Lean certificate.

From the repository root with the pinned Mathlib cache:

~~~sh
lake build QuinticTrees
lake env leanchecker --fresh QuinticTrees
lake env lean -t0 -DwarningAsError=true papers/quintic-trees/Audit.lean
~~~

For the finite calculation use C++17 and Python with NumPy and SymPy (tested with 1.26 and 1.14 respectively). Run from the repository root with assertions enabled, using Bash:

~~~sh
cd papers/quintic-trees/certificate
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
tempdir=$(mktemp -d)
echo "check:$tempdir"
python3 lattice.py > "$tempdir/lattice"
test "$(wc -l < "$tempdir/lattice")" = 17
python3 sections.py
python3 discriminants.py
g++ -std=c++17 -O3 -Wall -Wextra -pedantic sieve.cpp -o "$tempdir/sieve"
python3 prepare.py | "$tempdir/sieve" > "$tempdir/out"
cmp "$tempdir/out" survivors.txt
python3 incidence.py > "$tempdir/incidence"
test "$(wc -l < "$tempdir/incidence")" = 40
python3 residuals.py
echo "CHECK-PASS"
~~~

The scripts use only the sources and data in this directory. The temporary directory contains all generated files for the calculation.
The first three checks enumerate the 17 contact classes, verify section ranks, and test the two discriminants. The C++ program exhausts 889,811 quadric representatives and 1,464 cubic and 12 quartic sections. Its output must match [survivors.txt](certificate/survivors.txt) byte for byte. Each row gives the degree followed by coefficients modulo 11; row numbers start at zero. Quadratic monomials use pairs of indices in lexicographic order with repetition, and higher degrees use exponent tuples in increasing lexicographic order. The final two scripts check configurations and residual curves. In the incidence table the first four columns are row number, lines, conics and number of doubled components; the final dictionary counts exceptional contact points by (number of distinct images, maximum local intersection, total multiplicity).
