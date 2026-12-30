# Source of the bounded-torsion covering theorem

This directory contains the 52 upstream Lean modules needed to import
[`PFR.TorsionEndgame`](https://github.com/teorth/pfr/blob/f494b1178185ae80757f60a08276e1b2fbdbc66f/PFR/TorsionEndgame.lean#L974-L978).
The code and [license](LICENSE) are unchanged from
[teorth/pfr at f494b1178185](https://github.com/teorth/pfr/tree/f494b1178185ae80757f60a08276e1b2fbdbc66f).
The license for these files is Apache 2.0. The MIT license at the root
of the FourXorGames package covers our own code.

Only the source dependency of the theorem `torsion_PFR` is included.
The enclosing project builds this subset with its own Lean and mathlib
4.37.1 pins. The upstream project originally used Lean 4.37.0-rc2.
From this directory, `sha256sum -c SHA256SUMS` checks the sources.
Upstream changes outside the 52 modules are irrelevant to this import.
