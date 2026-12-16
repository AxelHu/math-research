<!-- 148 additive -->
# Sections of the Fermat sextic and septic in degrees twelve and thirteen

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SepticSections.lean) · [Audit](Audit.lean) · [Certificate](certificate)

The only geometrically integral genus-zero curves defined over ℚ through degree thirteen on x⁶+y⁶=z⁶+w⁶ and x⁷+y⁷+z⁷+w⁷=0 are the rational lines. More generally, on the prime Fermat surface of degree p ≥ 7, any geometrically integral curve defined over ℚ of degree 2p−1 is cut out residually to a rational line by a quadric.

The proof uses the [prime contact identities](../prime-fermat), the [sextic lattice](../sextic-contacts), and two earlier special-fiber tests: [Frobenius on a complete intersection](../quintic-trees) and [the star obstruction](../sextic-trees). The two new degrees behave quite differently in the two models: one linear system per degree on the septic, versus 50,539 geometric presentations on the sextic.

**Conditional application.** Assuming non-density on the two surfaces, there are O(B^(1/7)) primitive nontrivial ordered equal sums of two sixth or seventh powers with positive roots at most B. Assuming the truncated Vojta statement in the paper, the bound holds jointly over all exponents at least six. It does not assert finiteness or the absence of collisions.

## Verification

Lean checks contact arithmetic in degree 2p−1, the ten node counts over the field of 19 elements, and the bounds for multiplicities and stars on the sextic. The geometric inputs, section search and counting application are not formalized. From the repository root:

~~~sh
lake build SepticSections
lake env lean -t0 -DwarningAsError=true papers/septic-sections/Audit.lean
lake env leanchecker --fresh SepticSections
~~~

The exact geometric certificate uses Bash, Python 3.11+, NumPy, SymPy and a C++20 compiler supporting signed 128-bit integers (tested with g++). Keep assertions enabled. It reads the earlier lattice checker and basis in [sextic-contacts](../sextic-contacts/certificate) and the line jets in [sextic-trees](../sextic-trees/certificate).

~~~bash
set -eo pipefail
cd papers/septic-sections/certificate
t=$(mktemp -d)
g++ -std=c++20 -O3 enumerate.cpp -o "$t/enumerate"
python3 lattice.py "$t/enumerate"
for D in 6 7; do
  g++ -std=c++20 -O3 -DD0=$D sieve.cpp -o "$t/run$D"
done
for pair in "6 0" "6 12" "6 13" "7 12" "7 13"; do
  read D d <<< "$pair"
  mode=0
  if [[ $d == 0 ]]; then mode=1; fi
  python3 prepare.py "$D" "$d" > "$t/in-$D-$d"
  "$t/run$D" "$mode" 0 1 < "$t/in-$D-$d" > "$t/out-$D-$d"
  python3 inspect_sections.py "$D" "$d" < "$t/out-$D-$d"
done
~~~

- The lattice pass rederives the required set. Each row in [classes.txt](certificate/classes.txt) gives a label, degree, arithmetic genus, degree k of the cutting form, then the zero-based line indices to subtract with repetitions. The labels need not be consecutive.
- Degree 0 in the commands means the full quadric system on the sextic (part of degree 12); degree 12 on that surface handles only the remaining systems. The table in Section 4 specifies the counts. Each survivor records a label, k, and the coefficients in lexicographic order of exponent quadruples with first coordinate below D.
- The larger searches can take hours on one core. To divide a stream into n shards, replace the last two arguments `0 1` of the executable with `s n`, once for each s from 0 through n−1, reusing the same input file. Concatenate the outputs before the inspection step. Each shard reports the full number tested and its own retained count.
- The last step counts ranks, checks the exceptional quadrics, and verifies splitting of the remaining sextic cycles by direct substitution. The remaining geometric arguments are in Section 5.
