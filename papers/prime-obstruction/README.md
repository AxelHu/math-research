<!-- 322 algebra -->
# Sharp prime-degree obstructions to ordered cancellation in permutation tables

[PDF, 10 pages](paper.pdf) · [TeX](paper.tex) · [Formal proofs](../../formal/PrimeObstruction.lean) · [Queries](Audit.lean) · [Four-letter check](four.py)

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

Which integer multiples of a balance of the rows can be put in a
single order admitting free cancellation in every column? For a
finite table the sharp universal multiplier through integral Magnus
degree c is the least common multiple of 1 through c. The table of
all matchings of two m-letter alphabets witnesses sharpness for
every c below m. For exact cancellation its index has prime
divisors exactly the primes below m. The degree-p obstruction
persists on the translations of the plane over the field of odd
prime order p, with a lift of multiplicity one through degree p−1.

## Verification and theorem map

The [source directory](../../formal/PrimeObstruction/) has 73 modules.
Names below are relative to `PrimeObstruction`.

* `Integral.universal` and `Integral.alternating_universal` construct
  one word for every balanced column at once. `Series.Word.realization`
  supplies the integral word. The alternating version assumes total
  count zero, automatic with at least one balanced column.
* `Symmetric.factorial_lift` and `Symmetric.small_prime_support`
  concern exact cancellation, with no bound on the Magnus degree.
* `Integral.full_iff` and `Integral.alternating_full_iff` give
  the whole integral range below m. `Integral.prime_dvd`,
  `Integral.exact_spectrum` and `Integral.avoids_at_lower_degree`
  identify the primes and their detection degrees.
* `Integral.Four.four_dvd` proves the degree-four obstruction modulo
  two. `Integral.Four.four_iff` gives the exact integral answer in
  degree four on four letters. The independent Python script checks
  the finite identity, without enumerating arbitrary words.
* `prime_dvd_of_through` and `prime_dvd_of_erases` give the plane
  obstruction. `plane_cutoff` is the integral equivalence for
  multiplicity one, using the [Cayley library](../../formal/CayleyGame.lean).
  The change of convention that kills one question is explained
  in the paper.

These results distinguish truncated indices from the exact lifting
index. No formula for all valuations of the latter is claimed.

## Reproduction

Compile paper.tex three times with pdfLaTeX. From the repository
root with the pinned Lean 4.29.0 toolchain and mathlib cache, run

~~~sh
lake build PrimeObstruction
lake env lean papers/prime-obstruction/Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v PrimeObstruction
python3 papers/prime-obstruction/four.py
~~~

The entry point and the 73 modules are the kernel replay targets.
The 20 queries report only subsets of `propext`, `Classical.choice`
and `Quot.sound`. The finite expansion comparison in Lean uses
kernel reduction. The Python check needs only the standard library.
