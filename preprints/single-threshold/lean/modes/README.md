# Rare odd steps on the line

This is the finite-walk and recurrence supplement to the section on rare odd steps. It is independent of the other proof package. It uses the same version of Lean and the same dependencies.

* [RMGreen](RMGreen.lean) proves a bound on expected visits before killing at negative sites. It needs only a positive probability of a strictly positive step.
* [RMExit](RMExit.lean) defines the four-step recursion and proves the harmonic identity with a finite remainder. The assumptions on the negative root appear in `Root`.
* [RMTimeout](RMTimeout.lean) bounds the survival probability at every finite horizon. The theorem `overshoot` proves convergence to the explicit probability with no separate extinction hypothesis.
* [RMMode](RMMode.lean) factors the centered difference equation and proves that every decaying homogeneous solution is a multiple of the negative root to the power of the index.
* [RMWitness](RMWitness.lean) gives size inequalities for the root, for the coefficient of the negative even letter and for the detected limit.
* [RMPlateau](RMPlateau.lean) combines the recurrence with an observed cap increment and the variation bound to give the witness length. It also checks positivity and cancellation by the three-level average.

The integration over translations, the density and layer construction, the particular solution and its estimates, phase differentiation and the transform argument in the paper are not formalized by this supplement. In particular the hypotheses on size and variation in the last two files still need those estimates.

## Replay

Use Lean 4.29.0 on Linux with Python 3.10 or newer. Supply a Lake project whose nine dependencies already have the revisions in [verify.py](verify.py) and their required objects. Run

```sh
python3 -B -u verify.py /path/to/project
```

The script compiles the six modules and [Routes](Routes.lean) in a fresh temporary directory using only the dependency paths. It checks the local declarations, runs the kernel replay on all six modules and compares the object and source hashes. The joint audit counts 75 proof constants, including internal ones. The allowed axioms are propositional extensionality, classical choice and quotient soundness.
