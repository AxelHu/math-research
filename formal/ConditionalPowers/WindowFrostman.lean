import ConditionalPowers.WindowCell
import Mathlib.Tactic
noncomputable section
open MeasureTheory Metric Set
namespace ConditionalPowers.WindowFrostman
open TubeGridLabels WindowCell LabelNetGeometry
theorem first_grid {b : ℕ} (z : E b) (R M : ℝ) (hR : 0 ≤ R) (hM : 1 ≤ M) :
    ∃ I : Finset (Fin b → ℤ), (∀ x ∈ closedBall z R, tag M⁻¹ x ∈ I) ∧
      (I.card : ℝ) ≤ (2*R+3)^b * M^b := by
  let n := ⌈R*M⌉₊
  have hpos : 0 < M := by linarith
  refine ⟨labelWindow (fun i => z i / M⁻¹) n, ?_, ?_⟩
  · intro x hx
    apply tag_mem _ (inv_pos.mpr hpos)
    have hh : R*M ≤ (n:ℝ) := Nat.le_ceil _
    exact (mem_closedBall.mp hx).trans (by rw [← div_eq_mul_inv]; exact (le_div_iff₀ hpos).mpr hh)
  · rw [label_window_card,Fintype.card_fin,← mul_pow]
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    have hlt : (n:ℝ) < R*M+1 := Nat.ceil_lt_add_one (mul_nonneg hR hpos.le)
    nlinarith

theorem all_radii {b : ℕ} (μ : Measure (E b)) [IsProbabilityMeasure μ]
    (C s : ℝ) (hs : 0 ≤ s)
    (h : ∀ z r, 0 < r → r ≤ 1 → μ.real (ball z r) ≤ C*r^s) :
    ∀ z r, 0 < r → μ.real (ball z r) ≤ (max C 1)*r^s := by
  intro z r hr
  by_cases hsmall : r ≤ 1
  · exact (h z r hr hsmall).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))
  · have hmass : μ.real (ball z r) ≤ 1 := by
      simpa using measureReal_mono (μ:=μ) (subset_univ (ball z r))
    exact hmass.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_rpow (le_of_not_ge hsmall) hs))

theorem bad_mass {b : ℕ} (μ : Measure (E b)) [IsProbabilityMeasure μ]
    (C s : ℝ) (hs : 0 ≤ s)
    (h : ∀ z r, 0 < r → r ≤ 1 → μ.real (ball z r) ≤ C*r^s)
    (r : ℝ) (hr : 0 < r) (B : Set (E b)) (I : Finset (Fin b → ℤ))
    (hI : ∀ x ∈ B, tag r x ∈ I) :
    μ.real B ≤ (I.card:ℝ) * ((max C 1)*((b:ℝ)+2)^s*r^s) := by
  classical
  have hB : B ⊆ ⋃ k ∈ I, cell r k := fun x hx => Set.mem_iUnion₂.mpr ⟨_,hI x hx,rfl⟩
  have hc (k : Fin b → ℤ) : μ.real (cell r k) ≤ (max C 1)*((b:ℝ)+2)^s*r^s := by
    by_cases hn : (cell r k).Nonempty
    · obtain ⟨z,hz⟩ := hn
      have hsub : cell r k ⊆ ball z (((b:ℝ)+2)*r) := by
        intro x hx
        exact mem_ball.mpr ((cell_diameter r hr x z (hx.trans hz.symm)).trans_lt (by nlinarith))
      have hh := (measureReal_mono (μ:=μ) hsub).trans (all_radii μ C s hs h z _ (by positivity))
      simpa only [Real.mul_rpow (by positivity : (0:ℝ)≤(b:ℝ)+2) hr.le,mul_assoc] using hh
    · rw [not_nonempty_iff_eq_empty.mp hn, measureReal_empty]
      exact mul_nonneg (mul_nonneg ((by norm_num : (0:ℝ)≤1).trans (le_max_right _ _))
        (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hr.le _)
  calc
    _ ≤ _ := measureReal_mono (μ:=μ) hB (measure_ne_top μ _)
    _ ≤ _ := measureReal_biUnion_finset_le I _
    _ ≤ ∑ _k ∈ I, ((max C 1)*((b:ℝ)+2)^s*r^s) := Finset.sum_le_sum fun k _ => hc k
    _ = _ := by simp
end ConditionalPowers.WindowFrostman
