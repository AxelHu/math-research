import MovingExceptions.FixedFamilies

/-! A factor of dimension strictly below the number of rows forces
zero volume. These are sufficient conditions for the sharpness charts
which use only the given set and its actual factor map. -/
noncomputable section
namespace MovingExceptions.Fixed
open Module Set MeasureTheory
open scoped ENNReal

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {k : ℕ}

theorem scalar_null (F : Y → ℝ) (hF : ContDiff ℝ 1 F)
    {S : Set Y} (hs : dimH S < 1) : volume (F '' S) = 0 := by
  have h := (hF.contDiffOn.dimH_image_le convex_univ (subset_univ S)).trans_lt hs
  have h' := hausdorffMeasure_of_dimH_lt (d := 1) (s := F '' S) (by simpa using h)
  simpa [hausdorffMeasure_real] using h'

theorem vector_null (F : Y → Fin k → ℝ) (hF : ContDiff ℝ 1 F)
    {S : Set Y} (hs : dimH S < k) : volume (F '' S) = 0 := by
  have h := (hF.contDiffOn.dimH_image_le convex_univ (subset_univ S)).trans_lt hs
  have h' := hausdorffMeasure_of_dimH_lt (d := k) (s := F '' S) (by simpa using h)
  rw [← hausdorffMeasure_pi_real,Fintype.card_fin]
  simpa using h'

variable (A : W →ₗ[ℝ] (X → ℝ)) (K : Set X) (U : Submodule ℝ W)
    (P : X → Y) (B : U → Y → ℝ)
    (hb : ∀ u, ContDiff ℝ 1 (B u)) (he : ∀ u : U, ∀ x ∈ K, B u (P x) = A u.val x)

include hb he

theorem scalar_factor (hu : U ≠ ⊤) (hd : dimH (P '' K) < 1) :
    dimH (Set.univ : Set (Fin 2 → W)) ≤
      dimH (exceptional A K 2) + ↑(finrank ℝ W - finrank ℝ U - 1) := by
  apply one_combination A K U hu
  intro f
  apply measure_mono_null _ (scalar_null (B f) (hb f) hd)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨P x,mem_image_of_mem P hx,he f x hx⟩

theorem vector_factor (hd : dimH (P '' K) < k) :
    dimH (Set.univ : Set (Fin k → W)) ≤
      dimH (exceptional A K k) + ↑(k * (finrank ℝ W - finrank ℝ U)) := by
  apply all_combinations A K U
  intro a
  let F (y : Y) (i : Fin k) := B (a i) y
  have hF : ContDiff ℝ 1 F := contDiff_pi.mpr fun i => hb (a i)
  apply measure_mono_null _ (vector_null F hF hd)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨P x,mem_image_of_mem P hx,funext fun i => he (a i) x hx⟩

end MovingExceptions.Fixed
