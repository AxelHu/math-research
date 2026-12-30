# Finite checks

Run from this directory with Python 3.11 or later and a C++17 compiler. Python assertions must be enabled. All Python code uses the standard library. The C++ enumerator is intended for the five small primes in the command. Its bit masks are sized for those cases.

```bash
set -euo pipefail
python3 -B filtered.py
cd records
python3 -B checks.py
python3 -B affine179.py
work=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -Wextra -pedantic split.cpp -o "$work/split"
"$work/split" 5 11 17 23 29 >"$work/normalized.txt"
diff -u normalized.txt "$work/normalized.txt"
python3 -B verify.py
```

## Recorded witnesses in Part VIII

- [checks.py](records/checks.py) checks the three small witnesses. The tuples (prime, order, two ranks, quadratic discrepancy, real increment, imaginary increment) are (5, 3, 5, 5, 1, −24, −2), (7, 4, 8, 8, 5, −44, 2) and (7, 5, 11, 11, 1, −56, 4).
- [split.cpp](records/split.cpp) regenerates the normalized partitions for the exceptional order-three calculation. The five counts in prime order are 1, 4, 1, 1 and 0. [verify.py](records/verify.py) uses the checked-in [normalized.txt](records/normalized.txt) and tests the orderings and affine images.
- [affine179.py](records/affine179.py) checks both upper witnesses in Corollary 51.2. It works in pairs with the square of the second basis element equal to −1. At order 36 the parameter is (138, 162), all 179 columns match and the quadratic discrepancy is 104 modulo 179. At order 60 the parameter is (19, 78), all 179 columns match and both ranks after removing translations are 412 in 413 columns. Signed nonzero hit differences −1, 1 and 60 have counts 10,680, 10,620 and 1. The normalized moment is `1 + (178 / 179^8) (−21300 − 60i)`.

These witnesses give upper bounds. Exclusion of smaller orders uses the arguments in the paper. The first quadratic order over the field of size 179 is 36. The first nonreal order for the indicated line lies in **[44, 60]**. The program does not resolve that interval.

## Fixed readouts in Part IX

[filtered.py](filtered.py) checks the integral column spans for the cone, the five-slope integer witness over the field of size nine and the stated finite split-profile counts. These are checks of specific data. The extension-field statements with unbounded parameters use the proofs in the text.
