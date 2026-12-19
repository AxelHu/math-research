import SemifieldMarkers

/-! Section 4, in both its local and affine-averaged forms. Both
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

example {p u a : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] (D : ℕ)
    (S : Set (Vec p a)) [Fintype S]
    (R : S → ι → MvPolynomial (Fin a) (ZMod p))
    (hzero : ∀ x i, MvPolynomial.eval 0 (R x i) = 0)
    (hdeg : ∀ x, (∑ i, (R x i).totalDegree) ≤ D)
    (hu : 1 ≤ u) (hua : u ≤ a) :
    let M := fun k => (Fintype.card (BoundedCode p u k) : ℚ)
    let tau := 3 * M ((p-1)*u/3) * M ((p-1)*D) / (p:ℚ)^u
    ((p:ℚ)^a-1)/((p:ℚ)^u-1) * ((Fintype.card S : ℚ) - (p:ℚ)^a * tau) ≤
      (Nat.card (Survivors S R) : ℚ) := by
  have h := progression_count D S R hzero hdeg hu hua
  have hc : Fintype.card (Code p u) = Fintype.card (BoundedCode p u ((p-1)*u/3)) := rfl
  simp only [progressionCap,Nat.cast_mul,Nat.cast_ofNat,hc] at h
  dsimp only
  convert h using 2; ring
