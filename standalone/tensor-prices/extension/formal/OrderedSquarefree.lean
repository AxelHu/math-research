module

public import OrderedSquarefree.Results

@[expose] public section

/-!
# Ordered lifting for homomorphisms with squarefree images

For a finite input group, only the orders of the individual image
groups are constrained. The target groups may differ, may be
nonabelian and need not be finite.

* `OrderedPhases.Squarefree.complete` treats every finite subfamily.
* `OrderedPhases.Squarefree.lift_word` gives an actual alternating
  word for each balanced vector with column-dependent answer types.
* `OrderedPhases.Squarefree.lattice_eq` identifies the attainable
  and relation lattices for a common alphabet.
* `OrderedPhases.Squarefree.powers` gives scalar power bounds after
  arbitrary faithful relabelling within each column.

The input is first replaced by its joint image. At the smallest
prime p dividing the group order, Burnside transfer in the individual
images yields a common normal p-complement. Multiplication of its
elements by Sylow elements gives a bijection of row sets preserving
the product partitions. It need not be a group homomorphism.

The main integral step, `OrderedPhases.Squarefree.integrate`, splits
one column at a time into a sum along its kernel and a sum of
differences of translates. This gives annihilators supported on the
primes of either factor. Bézout's identity and the prime-order
readout theorem finish the argument.
-/
