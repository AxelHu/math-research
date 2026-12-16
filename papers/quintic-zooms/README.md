<!-- 150 additive -->
# Wild stars on the Fermat quintic

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/QuinticZooms.lean) · [Audit](Audit.lean) · [Certificate](certificate)

On x⁵+y⁵+z⁵+w⁵=0 the geometrically integral genus-zero curves defined over ℚ of degree at most twelve are the three rational lines and one conic. This extends [the degree-eleven classification](../quintic-trees). We use a necessary test with adjoint differentials, valid even for nonreduced complete intersections. In two characteristic-seven configurations the usual [star obstruction](../sextic-trees) alone is inconclusive. Following a degeneration at two centers at a common scale, then along their shared line, forces a genus-one component.

**Conditional application.** Under non-density of rational points on this surface, there are O(B^(2/13)) primitive nontrivial ordered solutions of a⁵+b⁵=c⁵+d⁵ with positive roots at most B. Under truncated Vojta for rational points on curves and surfaces the same bound holds jointly over all exponents at least five, using [the higher powers result](../septic-sections). This does not prove finiteness or exclude individual solutions.

## Verification

Lean covers the numerical inequalities in the exceptional-cluster argument, the two Newton estimates, ramification accounting and the final change of scale. It does not prove the geometric inputs, the enumeration or the arithmetic corollary. From the repository root:

~~~sh
lake build QuinticZooms
lake env lean -t0 -DwarningAsError=true papers/quintic-zooms/Audit.lean
lake env leanchecker --fresh QuinticZooms
~~~

The geometric certificate uses Bash, Python 3.11+, NumPy, SymPy and C++20. Leave assertions enabled; the Frobenius header is shared with [septic-sections](../septic-sections/certificate). The cubic searches can take hours on one core.

~~~bash
set -eo pipefail
cd papers/quintic-zooms/certificate
t=$(mktemp -d)
python3 lattice.py
for p in 7 11 13; do
  g++ -std=c++20 -O3 -DP0=$p sieve.cpp -o "$t/s$p"
  python3 prepare.py "$p" systems | "$t/s$p" 0 0 1 > "$t/f$p"
done
for k in 2 3 4 5 6 8; do
  p=13
  if [[ $k -le 3 ]]; then p=7; fi
  g++ -std=c++20 -O3 -DP0=$p -DK0=$k differentials.cpp -o "$t/a$k"
done
python3 identify.py 11 < "$t/f11"
for k in 4 5 6 8; do
  awk -v k="$k" '$2==k' "$t/f13" | "$t/a$k" $((2*k+5))
done > "$t/res13"
python3 identify.py 13 < "$t/res13"
python3 prepare.py 7 quadrics | "$t/s7" 0 0 1 > "$t/quads"
"$t/a2" 11 < "$t/quads" > "$t/res7"
python3 prepare.py 7 filter < "$t/f7" > "$t/cubics"
python3 prepare.py 7 affine > "$t/factors"
for j in 34 35; do
  "$t/s7" "$j" 0 1 < "$t/factors" >> "$t/cubics"
done
"$t/a3" 12 < "$t/cubics" >> "$t/res7"
python3 identify.py 7 < "$t/res7"
~~~

- [classes.txt](certificate/classes.txt) gives a label, arithmetic genus, cutting degree and line labels with repetitions. Case 3 is ruled out by a negative intersection. For cases 34 and 35 the file verifies the class; the cubic systems actually used are derived in the text.
- To parallelize, replace the last two arguments `0 1` to the sieve executable with `s n` for s from 0 to n−1, reusing the input. Concatenate all shard outputs. The tested count on stderr is for the whole system, the number retained is per shard.
- Each row passed between tests gives the case (5 is a dummy label for the unrestricted quadrics at 7), cutting degree, then coefficients in lexicographic order of exponent quadruples with first coordinate below five. Section 3 gives the counts. The final programs identify 311 cycles at 11, 46 at 13, and 10 quadrics plus 19 cubic sections at 7. The remaining geometric exclusions are in Sections 4–6.
