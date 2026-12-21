<!-- 305 algebra -->
# Three scales for permutation moments of quadratic phase states

AxelHu, with Codex · Preprint 305 · [PDF](paper.pdf) · [TeX](paper.tex)

The same seven cubic readouts give three different questions. For every
prime $p\equiv1\pmod8$, three copies detect every nonlocal quadratic
phase. For the conjugate pair in this paper the complex comparison order
is comparable to $\log q_p$, where $q_p$ is the least prime congruent
to $\pm1$ modulo eight that is a quadratic nonresidue modulo $p$.
Using only magnitudes takes order $\log p$.

Three copies suffice for complex comparison at relative prime density
$2047/2048$. Four copies leave a tail of density $2^{-844847}$.
The exact criteria for orders three and four hold at every allowed
prime. The first prime that requires five copies for the absolute
comparison is $1163257$.

## Three copies and small witnesses

Run the following from the project root with Python 3.11 or later.
The two programs use the standard library and require no network access,
saved search results or random seeds.

~~~sh
python3 -B tools/check_phase_scales.py
python3 -B tools/phase_scales_wiring.py
python3 -B tools/phase_scales_wiring.py --field 41 17
python3 -B tools/phase_scales_wiring.py --field 113 51
~~~

[The classification program](../../tools/check_phase_scales.py)
enumerates the first permutations up to row relabelling, then adds
independent subsets of equality constraints. The characteristic-zero
calculation uses exact rational kernels with integral bases. It records
all prime divisors that could obstruct reducing those bases or the
selected principal minors, including primes of even valuation.

| Quantity | Result |
|---|---:|
| Representatives of first permutations | 8051 |
| Cases with one identically zero defect matrix | 6827 |
| Remaining cases of dimension two / three | 1220 / 4 |
| Restrictions counted, with multiplicity | 27648 |
| Possible exceptional primes in the allowed progression | 17, 41, 73 |
| Independent odd norm classes at three copies | 11 |

Each line labelled `line` reports the first permutations, defect direction,
pivot minor, extra-equation gcd and signed scale of one row in the
eleven-test table. The second permutation at the first site has images
`102`. At all other sites it agrees with the first. The program checks
these lines over the integers and reconstructs the full matching system
over the exceptional fields. It checks three four-copy witnesses,
the two examples at $H_p=7$, and the four- and five-copy boundary examples of Section 7.4. The full four-copy calculation is below.

[The wiring program](../../tools/phase_scales_wiring.py) constructs the
seven single-site omissions and the two signed four-block tests. Its
verifier takes only the final permutations and the field data. It
reconstructs all $14k$ equations on $8k$ variables, solves for the full
kernel, diagonalizes the restricted forms by congruence and checks their
rank and determinant character against a principal minor of the bordered
matrix. All moments use $\psi(t)=\exp(2\pi i t/p)$ with the positive
square root in the Gauss sum at the allowed primes.

### Export or check a test

~~~sh
mkdir -p build/phase-scales
for kind in sign absolute direct; do
  file="build/phase-scales/$kind.txt"
  python3 -B tools/phase_scales_wiring.py --emit "$kind" > "$file"
  python3 -B tools/phase_scales_wiring.py --verify "$file"
done
~~~

The text format has 14 lines, one permutation per line. Adjacent lines
are the two parties at one site in the order of the paper. Each line
lists the zero-based input indices for successive output rows. The
default field is $p=17$, $\theta=6$. Use `--field P THETA` for another
prime and root on both export and verification. The `direct` example
is specific to 17 and uses identical permutations for both parties.

| Test | Copies | Kernel dimension | Plus moment | Minus moment |
|---|---:|---:|---:|---:|
| `sign` | 20 | 24 | $17^{-113/2}$ | $-17^{-113/2}$ |
| `absolute` | 20 | 24 | $17^{-56}$ | $17^{-113/2}$ |
| `direct` | 3 | 6 | $17^{-13/2}$ | $17^{-7}$ |

The signed construction supplies a uniform upper bound. For this
particular prime both optimal comparison orders are three.

## Verification

[PhaseScales](../../formal/PhaseScales.lean) imports
[PhaseScales.Results](../../formal/PhaseScales/Results.lean).
[Statement.lean](Statement.lean) restates the formal results.
[Audit.lean](Audit.lean) checks the library's declarations and transitive axioms.

~~~sh
lake build PhaseScales
lake env lean -DwarningAsError=true papers/phase-scales/Statement.lean
lake env lean -DwarningAsError=true papers/phase-scales/Audit.lean
lake env leanchecker -v PhaseScales
~~~

The formalization uses the pinned Lean and Mathlib 4.29.0 and the
matching, probe and general-position results of
[Preprint 303](../phase-detection/README.md). It covers Theorem 1.1
on the seven specified sites. It proves the local quotient description,
three-copy detection for every nonlocal quadratic form, both comparison
scales, inequivalence of all grouped powers and existence of a separating
sequence. The formal upper bound uses polarized three-row probes based
at the same readout. It includes a two-block absolute test. The lower
bound uses character orthogonality on the bordered matrix.

The common integer wiring across primes, the exact finite
classifications in Sections 5 and 7, the limiting distribution in
Section 6 and the rational expansions in Section 8 are proved separately
in the paper, with the checks described here. No finite enumeration
is an axiom of the Lean development.

## Four-copy classification

The [C++ enumeration](../../tools/phase_scales_four.cpp) uses GCC,
C++17, signed 128-bit intermediates with overflow detection and
Boost.Multiprecision headers. Keep the checks enabled. The
[integer verifier](../../tools/phase_scales_verify.py) uses
Python with python-flint 0.9.0. From the project root run

~~~sh
mkdir -p build/phase-scales
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all \
  tools/phase_scales_four.cpp -o build/phase-scales/four
build/phase-scales/four build/phase-scales/dets.txt
python3 -B tools/phase_scales_verify.py verify build/phase-scales/dets.txt \
  --output build/phase-scales/tables --jobs 3
python3 -B tools/phase_scales_verify.py example 327881 --output build/phase-scales/tables
~~~

The last command decodes a witness into two rows of permutations
and evaluates the full field matching system. Try 1163257 for a case
where the four-copy sign comparison succeeds and the magnitude
comparison fails. The five-copy test at this prime is checked by
`check_phase_scales.py`.

The enumeration fixes the first site and takes representatives under
conjugation and inversion. Its output is ordered by primitive pair.
Each line consists of the two signed determinant coefficients after
removing their gcd, with the first positive, followed by a routing code.
The code stores six permutation indices in base 24 above bit 35. Its
low 36 bits contain up to six equality indices, written in consecutive
six-bit fields starting at the low end. The indices start at one in
lexical order of site and pair of rows. A zero ends the list.

| Check | Count |
|---|---:|
| Orbits | 4,207,183 |
| Primitive pairs off both axes | 3,614,307 |
| Distinct absolute norms | 2,491,628 |
| Odd primes occurring at odd valuation | 845,038 |
| Independent parity vectors | 844,847 |
| Tests reconstructed with integral bordered determinants | 844,918 |
| Allowed primes with absolute order at most four | 432,301 |

The verifier writes `units.txt` and `pairs.txt` for the individual and
paired sign conditions, `candidates.txt` for the set $E$ of Theorem 1.4,
and `witnesses.txt` for replay. It verifies all of $E$, including the
70 primes absent from the sign support. The largest prime dividing any
selected determinant content is 2399. The file digests use LF endings.

~~~text
5b64a0172c28ffa8718f593ebdd5ec752b6d575178460514acb0a19b0eaba183  dets.txt
a9cd152cb5fa029c9827f74de020499088316a27b2265bf86fe45790b1eeeb80  units.txt
729d501b4d2994ab0fefaf3b0bd7b259b4c2927b4c36d243b3d6fe7361234e0b  pairs.txt
b8160c36fd41ec331be484b936462c3c481d3c8653f406a45c1bb37f62037203  candidates.txt
~~~

## Rational expansion

The [radix check](../../tools/phase_scales_radix.py) uses only the
Python standard library. Run `python3 -B tools/phase_scales_radix.py`.
It verifies the elementary transfers, all 35 products in the height
bound, signed digit computations, and actual permutation tests. The
leading cost for one incoming signal per transfer is sharp in the
model of Section 8.1. Using two incoming signals already improves it.
The optimum over arbitrary permutations is open.

## Build the paper

~~~sh
mkdir -p build/phase-scales
for pass in 1 2; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory=build/phase-scales papers/phase-scales/paper.tex
done
~~~
