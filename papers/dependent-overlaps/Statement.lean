import DependentOverlaps

/-!
# Random reveal for quasi-Bernoulli sources

The direct estimate in Section 3 uses a finite nonnegative mass table.
The product test is required on every section, including after arbitrary
outside assignments. The second entry applies the estimate to slots of
words satisfying the quasi-Bernoulli inequalities. Both statements use
base-two logarithms and a natural exponential in the coefficient.
-/

#check DependentOverlaps.Reveal.SectionBounds.direct
#check DependentOverlaps.Reveal.random_reveal_direct
#check DependentOverlaps.Reveal.Quasi.words_direct
