import TernaryProjections.Quotients

/-!
# A common import for the two quotient libraries

The standalone common-state proofs import `Quotients`. The older
`TernaryProjections` library already builds the identical source under
its own module name. Re-export it here so that importing both libraries
in one file does not load two copies of the same declarations.
-/
