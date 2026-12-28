# LLT polynomials · Lean proofs for papers 347 and 348

[Common graph expansions](../../papers/common-graphs/) · [The modular defect](../../papers/modular-defect/)

This project uses **Lean 4.37.1** and the Mathlib revision in
[lake-manifest.json](lake-manifest.json). Run these commands here,
separately from the Lean 4.29 project at the repository root.

~~~sh
lake exe cache get
lake build CommutingLifts
lake env lean checks/TwoRow.lean
lake env lean checks/md-exact-axioms.lean
~~~

To replay the two sets of new modules with their imports available, run

~~~sh
xargs -n 3 lake env leanchecker -v < evidence/two-modules.list
xargs -n 3 lake env leanchecker -v < evidence/md-exact-modules.list
~~~

The first list has 67 modules and the second has 62. The shared source
tree also contains 314 supporting modules from [LLT positivity](../../publications/2612.09825/)
and [pairwise reconstruction](../../publications/2612.09835/). The two checks print
the statements and axiom dependencies of 19 and 32 selected declarations.
These use only the standard axioms propext, Classical.choice and Quot.sound.
The articles describe additional results proved on paper. Each article's
verification section identifies the boundary.
