# Coincidences and the endpoint

This independent package checks selected arguments in the sections on pairs of addresses and the quadratic law. It uses Lean 4.29.0.

## Entrances

- [ECDigits](ECDigits.lean) proves that a designated letter in the ordered pair and a single ordering bit in the remaining case give a five-symbol code. Equal designated-letter positions plus the letters already read must determine the unordered pair. Under this hypothesis the code is injective on length n pairs and the weighted count has base five.
- [ECRounding](ECRounding.lean) proves the strict two-coefficient separation margin for a radius below one quarter. It takes the tail inequalities comparing two candidates as inputs. It combines these with the five-symbol count and proves the existence of the slack in the strict entropy inequality when the determinant ratio is below one fifth.
- [ECMeeting](ECMeeting.lean) bounds the sum over the first split of two paths. Given the early contact estimate and the expansion on the final half, the bound tends to zero and contradicts any positive constant lower bound. The file also combines the two cylinder bounds in the full dimension argument.
- [ECRetention](ECRetention.lean) proves the finite good-block concatenation estimate, a concentration inequality for a sum of two nonnegative densities on a finite space and the absorption of a height-dependent allowance by the negative exponential in the Green sum.
- [ECArea](ECArea.lean) proves the actual integral formula for the pointwise cap loss of any finite family. The integrand vanishes above the sum. Twice the integral equals the sum over ordered distinct pairs.
- [ECObservation](ECObservation.lean) checks one-letter changes, the pair tail bound, cubic estimates, the filter coefficient and the signed test separating the spatial bias from normalization, including a finite-error version.

The Schur reduction, disintegration and surface integrals, almost sure entropy estimates, Hausdorff dimension argument, layer comparison and inversion of the spatial equation remain in the paper. The formal estimates do not by themselves construct the coincidence measure or prove the main theorems.

## Check

Run the following from this directory on Linux with Python 3.10 or later, the pinned Lean and a Lake project with the nine dependency revisions and compiled mathlib required in [verify.py](verify.py).

```sh
python3 -B -u verify.py /path/to/project
```

Only the dependency directories supply existing objects. The verifier uses a new temporary directory, treats warnings as errors, checks hashes and declarations through [Routes](Routes.lean), then replays all six modules. It permits only propositional extensionality, classical choice and quotient soundness.
