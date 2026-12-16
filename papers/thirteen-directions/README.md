<!-- 152 additive -->
# Two paths on the Fermat quintic

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ThirteenDirections.lean) · [Audit](Audit.lean) · [Certificate](certificate)

On x⁵+y⁵+z⁵+w⁵=0 there is no geometrically integral curve defined over ℚ of degree thirteen and geometric genus zero. Combined with [the degree-twelve result](../quintic-zooms), this leaves only the three rational lines and a conic through degree thirteen. In the final degeneration all visible components can be rational. We use multiplicities and two distinct paths across an intermediate annulus to rule out a rational specialization tree. A smaller Frobenius operator on adjoint forms speeds up the finite checks.

**Conditional application.** Under non-density of rational points on this surface, the primitive nontrivial ordered solutions of a⁵+b⁵=c⁵+d⁵ with positive entries at most B number O(B^(1/7)). Under truncated Vojta for rational points on curves and surfaces the same bound holds jointly over all exponents ≥5, using [the result for higher powers](../septic-sections). Neither statement proves finiteness of primitive solutions.

## Verification

The Lean library checks order and ramification inequalities, the scale comparison and the path argument given the local continuation conditions and the tree property. It does not formalize the specialization, finite searches or number-theoretic application. From the repository root:

~~~sh
lake build ThirteenDirections
lake env lean -t0 -DwarningAsError=true papers/thirteen-directions/Audit.lean
lake env leanchecker --fresh ThirteenDirections
~~~

The article uses [tests.tex](tests.tex), [cycles.tex](cycles.tex), [scales.tex](scales.tex) and [paths.tex](paths.tex). The certificate uses Bash, Python 3.11+, NumPy, SymPy, and C++20. Only the two affine searches need AVX2. Keep assertions enabled. A complete replay takes several CPU hours. From the repository root:

~~~bash
set -eo pipefail
cd papers/thirteen-directions/certificate
t=$(mktemp -d)
echo "replay directory: $t"
python3 lattice.py
for p in 7 11 13; do
  g++ -std=c++20 -O3 -DP0=$p sieve.cpp -o "$t/s$p"
  python3 prepare.py "$p" small | "$t/s$p" 0 1 > "$t/f$p"
done
test ! -s "$t/f11"
for p in 7 13; do
  g++ -std=c++20 -O3 -DP0=$p projective.cpp -o "$t/p$p"
  python3 adjoint.py "$p" | "$t/p$p" >> "$t/f$p"
done
python3 prepare.py 7 big | "$t/s7" 0 1 | python3 prepare.py 7 filter >> "$t/f7"
python3 affine.py > "$t/in"
g++ -std=c++20 -O3 -mavx2 affine.cpp -o "$t/aff"
"$t/aff" 0 20 0 1 0 < "$t/in" > "$t/out" 2> "$t/log"
python3 counts.py "$t/in" "$t/log"
cat "$t/out" >> "$t/f7"
for p in 7 13; do
  for k in $(awk '{print $2}' "$t/f$p" | sort -un); do
    n=$((2*k+5))
    if [ "$k" = 3 ]; then n=12; fi
    if [ "$k" = 9 ]; then n=21; fi
    g++ -std=c++20 -O3 -DP0=$p -DK0=$k differentials.cpp -o "$t/a$p.$k"
    awk -v k="$k" '$2==k' "$t/f$p" | "$t/a$p.$k" "$n"
  done
done > "$t/retained"
python3 identify.py < "$t/retained"
~~~

- [classes.txt](certificate/classes.txt) records the case, arithmetic genus, cutting degree and labels of lines to subtract (with repetitions). In row 35 it verifies the class; the actual presentation is by cubics as in §2. Forms passed from one test to another start with case and cutting degree. The rest is the coefficient list in increasing lexicographic order of exponent quadruples, omitting first exponents ≥5.
- To parallelize the affine search, replace `0 20 0 1 0` by `0 20 i n 0` for i from 0 to n−1, with separate output and log files. Concatenate the outputs; give all logs to [counts.py](certificate/counts.py) following the input file. The first two arguments delimit a half-open range of the 20 systems. Keep the last argument zero for a full run. The count check is independent of sharding and uses Burnside on the coefficient actions.
- Similarly split the sieve executable by replacing `0 1` with `i n`; its “tested” count concerns the whole input and “retained” is per shard. For the projective accelerator an optional argument selects one case; the last pivot for a case reports its total. The matrix interpolation is checked against direct expansion on sample entries during the searches. For the affine program a row uses 32 bytes with zero padding; the two halves of the multiplication table agree. The sums before byte reductions are bounded by six times the number of field summands, at most 26. The dot products are accumulated in wider lanes.
- The degree-twelve and quadric lists invoked in §4 are verified by [the preceding certificate](../quintic-zooms#verification). The present certificate identifies the required input classes by all 75 contacts.
