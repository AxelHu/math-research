<!-- 146 additive -->
# A star obstruction and rational curves on a Fermat sextic

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SexticTrees.lean) · [Audit](Audit.lean) · [Finite checks](certificate)

On a degree-m Fermat surface (m ≥ 4), a nonlinear curve of geometric genus zero specializing to standard lines in odd good characteristic p must place multiplicity at least p on one star: the m lines obtained by fixing one coordinate ratio in a pairing. This covers multiple components and multiple covers. A score of zero, one or two per incidence gives a contradiction with the Euler characteristic of a tree.

On x⁶ + y⁶ = u⁶ + v⁶, the only geometrically integral curves of geometric genus zero defined over the rationals of degree at most eleven are eight lines. The characteristic-13 test leaves 285 sections, all split into lines; the star obstruction rules them out. This extends the [classification through degree seven](../sextic-contacts).

**Conditional application.** Assuming truncated Vojta for rational points on curves and surfaces, there are O(B^(1/6)) primitive nontrivial equal sums of two nth powers with positive roots at most B, summed over all n ≥ 5. This uses the [quintic](../quintic-trees), [sextic](../sextic-contacts) and [prime](../prime-fermat) companion papers. It does not prove finiteness.

## Verification

The Lean library verifies the finite score obstruction for arbitrary bipartite incidence data, starting from the pole, ramification and angular inequalities. It does not formalize the geometric inputs, enumeration, Frobenius calculation or arithmetic application. From the repository root:

~~~sh
lake build SexticTrees
lake env lean -t0 -DwarningAsError=true papers/sextic-trees/Audit.lean
lake env leanchecker --fresh SexticTrees
~~~

The geometric search is a separate exact certificate. Run under Bash with Python 3.11+, NumPy, SymPy and a C++20 compiler with signed 128-bit integers (tested with g++). Keep assertions enabled. The lattice step also runs [the earlier checker](../sextic-contacts/certificate/check.py) and reads its basis file.

~~~bash
set -eo pipefail
cd papers/sextic-trees/certificate
tempdir=$(mktemp -d)
g++ -std=c++20 -O3 enumerate.cpp -o "$tempdir/enumerate"
python3 lattice.py "$tempdir/enumerate"
g++ -std=c++20 -O3 sieve.cpp -o "$tempdir/sieve"
python3 prepare.py | "$tempdir/sieve" > "$tempdir/survivors"
cmp survivors.txt "$tempdir/survivors"
python3 stars.py
~~~

- The first step derives 6,448 contact candidates and verifies all 2,142 presentations against the reduced list. Each row in [classes.txt](certificate/classes.txt) has a unique label, degree, arithmetic genus, degree k of the cutting form, then the zero-based line indices with repetitions. Labels need not be consecutive.
- The sieve covers 215,231 projective representatives. Each row of [survivors.txt](certificate/survivors.txt) gives the label, k, then the coefficients modulo 13 in lexicographic order on exponent quadruples of sum k with first coordinate below six.
- The last check verifies fixed-line multiplicities and splitting of the entire remaining cycle. Of 285 rows, 267 have no repeated residual lines, 3 have repetitions in a single star and 15 in two stars sharing a line.
