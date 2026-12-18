import SemifieldMarkers

/-! Section 4, for the equal ambient and restriction dimensions. Both
the degree condition and the number of ordered pairs are explicit. -/

open SemifieldMarkers.Progressions

example {p u : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] (D : ℕ)
    (S : Set (Vec p u)) [Fintype S]
    (R : S → ι → MvPolynomial (Fin u) (ZMod p))
    (hzero : ∀ x i, MvPolynomial.eval 0 (R x i) = 0)
    (hdeg : ∀ x, (∑ i, (R x i).totalDegree) ≤ D) :
    Fintype.card S - 3 * Fintype.card (Code p u) * Fintype.card (BoundedCode p u ((p-1)*D)) ≤
      Nat.card (Survivors S R) :=
  progression_count_local D S R hzero hdeg
