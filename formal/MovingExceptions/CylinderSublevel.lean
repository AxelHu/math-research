import MovingExceptions.DyadicIncidence

/-! Failure on an entire cylinder. The law is on addresses. The
coding map can be many-to-one. No boundary term for nearby source
points is needed at any transverse scale. -/
noncomputable section
namespace MovingExceptions.Strips

open Finset MeasureTheory Module Function
variable {Ω ι : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} [IsFiniteMeasure ξ]
  [Fintype ι] {D : Set Ω} {C : ι → Set Ω} {A τ : ℝ}

theorem cylinder_sum (hc : ∀ i, MeasurableSet (C i)) (hd : Pairwise (Disjoint on C))
    (P : ι → Prop) {B : Set Ω} (ht : ∀ i, ¬P i → C i ⊆ B) :
    ∑ i, ξ.real (C i) * miss (P i) ≤ ξ.real B := by
  classical
  let I := univ.filter (fun i => ¬P i)
  calc
    _ = ∑ i ∈ I, ξ.real (C i) := by
      unfold I
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : P i <;> simp [miss,h]
    _ = ξ.real (⋃ i ∈ I, C i) :=
      (measureReal_biUnion_finset (f:=C) (fun _ _ _ _ h => hd h)
        (fun i _ => hc i) (fun _ _ => measure_ne_top _ _)).symm
    _ ≤ _ := measureReal_mono (Set.iUnion₂_subset (fun i hi => ht i (mem_filter.mp hi).2))

theorem disjoint_mass (hξ : ξ.real Set.univ ≤ 1) (hc : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (Disjoint on C)) : ∑ i, ξ.real (C i) ≤ 1 := by
  have h := cylinder_sum (ξ:=ξ) hc hd (fun _ => False) (B:=Set.univ)
    (fun _ _ => Set.subset_univ _)
  simpa [miss] using h.trans hξ

def Sublevel (ξ : Measure Ω) (D : Set Ω) (g : Ω → ℝ) (A τ : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ 1 → ξ.real {x | x ∈ D ∧ g x ≤ u} ≤ A*u^τ

theorem decay (τ : ℝ) (j : ℕ) :
    (((2:ℝ)^j)⁻¹ ^ 2)^τ = (2 ^ (-(2*τ)))^j := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rw [inv_pow,← pow_mul,Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  ring_nf

theorem cylinder_failure (hc : ∀ i, MeasurableSet (C i)) (hd : Pairwise (Disjoint on C))
    (hD : ∀ i, C i ⊆ D) {g : Ω → ℝ} (hsub : Sublevel ξ D g A τ)
    (j : ℕ) (P : ι → Prop)
    (pass : ∀ i, ∀ x ∈ C i, ((2:ℝ)^j)⁻¹ ^ 2 < g x → P i) :
    ∑ i, ξ.real (C i) * miss (P i) ≤ A * (2 ^ (-(2*τ)))^j := by
  have hu : ((2:ℝ)^j)⁻¹ ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  rw [← decay]
  apply le_trans _ (hsub _ (by positivity) hu)
  apply cylinder_sum hc hd
  exact fun i hi x hx => ⟨hD i hx,le_of_not_gt fun h => hi (pass i x hx h)⟩

end MovingExceptions.Strips
