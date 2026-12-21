<!-- 309 algebra -->
# Site symmetries of permutation tests at the interpolation bound

AxelHu, with Codex · Preprint 309 · [PDF](paper.pdf) · [TeX](paper.tex)

How much symmetry can be imposed on a smallest permutation test?
An explicit twelve-site identity attains the maximum in a cubic
family. A quintic quotient already gives a different answer.

## Statements and limits

Let binary forms of odd degree \(e\ge3\) be read at every rational projective point over \(\mathbb F_p\), with \(p+1=em\) and \(m\ge3\). A witness matches two lists of \(m\) forms by a permutation at each site and has a nonzero discrepancy for a quadratic form on coefficients.

- The projectivities fixing each assigned permutation form a free cyclic group of order \(h\) properly dividing \(e\). Subtract the first input row from all rows and regard the rest as homogeneous coordinates. The degree onto the resulting projective curve is exactly \(h\). The curve itself has degree \(e/h\).
- The proof gives a separate criterion for rational functions. For a prime power \(q\) of characteristic \(p\), assume \(q+1=hN\), \(N\ge4\) and \(h<p\). A degree-\(h\) rational map taking exactly \(N\) values on the rational projective line is a quotient by \(h\) projectivities defined over \(\mathbb F_q\). The degree restriction holds automatically for prime fields.
- Three values admit a non-Galois example in degree eight over \(\mathbb F_{23}\) and full symmetric geometric monodromy in degree ten over \(\mathbb F_{29}\). In small characteristic there are also tame counterexamples with arbitrarily many values. The first example in our cubic extension family takes four values on \(\mathbf P^1(\mathbb F_{343})\).
- For \(p=12d-1,\ e=3d\) with \(d\) odd, four copies suffice outside an explicit common kernel. The twelve-site construction has rank asymptotic to \(8/9\) of the dimension of the nonlocal quadratic quotient. When \(d>1\), it gives every effective four-row wiring with cubic image up to the stated equivalences. At \(d=1\) we prove full detection without classifying all wirings.
- For \(p=20d-1\) with \(e=5d\) odd and either \(p>240^{14}\) or \(p\in\{59,139\}\) there is no effective four-row test with quintic image. At \(p=19\) the paper includes a four-row example detecting all nonlocal directions via its orbit.
- Rotations and reflections of the row labels alone cannot give a witness at the interpolation bound when \(m\ge12\). The proof also covers deletions. For cubics at \(p=29\), unrestricted and dihedral minima are respectively \(10\) and \(14\).

The rank fraction concerns dimensions. The quintic exclusion concerns the degree of the image curve. Neither establishes a failure of unrestricted detection at the bound. The general odd-degree question is open.

## Verification

### Finite computations

From the project root, two levels above this directory, run

~~~sh
python3 tools/check_high_degree.py
python3 tools/check_three_fibers.py
~~~

Use Python 3.9 or later with assertions enabled and a C++20 compiler. The default compiler is g++. Set CXX to a compiler executable to override it. The script compiles the catalogs in a temporary directory. Allow about 1.5 GiB of RAM for the largest census. Python uses only the standard library. The catalog generators use exact integer arithmetic. The reference run also passed with signed-overflow, shift and array-bound checking enabled.

The [split-fiber check](../../tools/check_three_fibers.py) enumerates the three-value partitions at 11, 17, 23 and 29. It checks the two prime-field examples, the determinant and inverse on the critical locus at 29, and a four-value example in characteristic seven. The checks below apply to the main census.

| Calculation | Value |
| --- | ---: |
| Positive norms for the twelve-site rectangle test | 600 |
| Largest positive norm | 16777216 |
| Candidate exceptional primes beyond 11 | 19 |
| Universal classes after coplanarity | 7 |
| Universal classes left by the repetition exclusion | 1 |
| Additional cubic systems of rank 28 | 92 |
| Rootless monic quintics over \(\mathbb F_{19}\) / projective representatives | 885096 / 131 |
| Completed output choices / interpolated pairs | 1777 / 146 |
| Quintic pairs excluded by repetition | 6 |
| Full-rank systems over \(\mathbb F_{41}\) | 23940 |
| Maxima for eight times the quintic mean squares | 8, 48, 160 |
| Completed pairs at 59 / excluded by repetition | 168 / 168 |
| Completed pairs at 139 / excluded by repetition | 408 / 408 |

The C++ generators are [high_degree_twelve_sites.cpp](../../tools/high_degree_twelve_sites.cpp), [high_degree_twenty_sites.cpp](../../tools/high_degree_twenty_sites.cpp) and [high_degree_quintic_census.cpp](../../tools/high_degree_quintic_census.cpp). The [driver](../../tools/check_high_degree.py) also verifies the expanded cyclotomic identity, the stabilizer, the examples at 19 and 29, and the rank recurrence against direct summation for \(1\le d\le35\).

To preserve intermediate catalogs for inspection, run

~~~sh
mkdir -p build
for program in twelve_sites twenty_sites
do
    g++ -std=c++20 -O3 -fsanitize=signed-integer-overflow,shift,bounds \
        -fno-sanitize-recover=all "tools/high_degree_$program.cpp" -o "build/$program"
    "build/$program" > "build/$program.dat"
done
for prime in 59 139
do
    g++ -std=c++20 -O3 -fsanitize=signed-integer-overflow,shift,bounds \
        -fno-sanitize-recover=all -DPRIME="$prime" tools/high_degree_quintic_census.cpp \
        -o "build/quintic_census_$prime"
    "build/quintic_census_$prime" > "build/quintic_census_$prime.dat"
done
python3 tools/check_high_degree.py --data build
~~~

### Lean scope

[HighDegree.lean](../../formal/HighDegree.lean) imports the thirteen modules
in [formal/HighDegree](../../formal/HighDegree). With the repository's
Lean and Mathlib 4.29.0 dependencies, run

~~~sh
lake build HighDegree
lake env lean -j1 -t0 -DwarningAsError=true papers/high-degree/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/high-degree/Audit.lean
lake env leanchecker -v HighDegree
~~~

[Statement.lean](Statement.lean) checks selected interfaces.
[Audit.lean](Audit.lean) checks every declaration in these modules and
their root, allowing only propext, Classical.choice and Quot.sound.
The kernel replay uses the imported environment. The only other project
library used is [PhaseDetection](../phase-detection/README.md).

| Module | Checked part |
| --- | --- |
| Twelve | Expanded integer coefficient table modulo the twelfth cyclotomic polynomial, bijectivity and matching over commutative rings |
| Lift | Homogeneous substitution in arbitrary degree and the full second-moment difference matrix |
| Balance | Involutions forced by a balanced self-match and vanishing discrepancy under a scalar swap |
| Symmetry | Fixed-point count for a partition into equal fibers and the numerical order bound |
| Descent | Proportionality of linear relations on a primitive high-degree polynomial triple, Hessian relation and differential identities after clearing denominators |
| FourValues | Constant cross product factor, radial nonvanishing and transfer of the local degree in the four-value argument |
| Coefficients, Reconstruction | Polynomial identities from lists of coefficients and evaluation of a rational substitution |
| ThreeValues, CriticalPoints | Three factorizations, Jacobian, simple critical points away from poles, a left inverse and distinct critical values in arbitrary fields of characteristic 29 |
| Frobenius | Derivative degree drop, coefficient gap and multiplicity jump |
| Gaps | Isolation and fixed-distance bounds for exceptional recurrence indices |
| Packing | Counting exceptional indices from the recurrence and distance bounds |

These are formalized parts of the proofs. The geometric arguments, full classifications, representation decomposition monodromy and the Wronskian estimates still rely on the manuscript and, where indicated, the executable checks.

## Typesetting

Run the following from the project root. No shell escape is needed.

~~~sh
mkdir -p build
for pass in 1 2 3
do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
        -output-directory=build papers/high-degree/paper.tex
done
~~~
