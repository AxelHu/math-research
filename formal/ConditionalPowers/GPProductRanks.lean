import ConditionalPowers.GPProductModel

/-! The same two cost tests work for the projected labels and the
one-coordinate augmentations required by the slicing theorem. -/

noncomputable section
namespace ConditionalPowers.GPProductRanks
open Set Function GaussianPins MeasureTheory
open GPProductModel OriginalGPDarkLaw GPLinearObservation OriginalChartStrictness

def V : Bool → Submodule ℝ X
  | false => ⊥
  | true => ⊤

section Labels
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (M : X →L[ℝ] Y)

theorem top : rk M (V true) = Module.finrank ℝ M.range := by
  have eq : (M.comp (V true).subtypeL).range = M.range := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,rfl⟩
    rintro ⟨x,rfl⟩
    exact ⟨⟨x,Submodule.mem_top⟩,rfl⟩
  rw [rk,eq]

theorem bot : rk M (V false) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (M.comp (V false).subtypeL).toLinearMap.finrank_range_le.trans_eq
    (finrank_bot ℝ X)

theorem low (i : Bool) : label M ≤ rk M (V i) + GPSharpness.cost i := by
  cases i
  · rw [bot,Nat.cast_zero,zero_add]
    exact min_le_right ..
  rw [top,GPSharpness.cost,add_zero]
  exact min_le_left ..

theorem attained : ∃ i, label M = rk M (V i) + GPSharpness.cost i := by
  rcases le_total (Module.finrank ℝ M.range : ℝ) exponent with h | h
  · refine ⟨true,?_⟩
    rw [top,GPSharpness.cost,add_zero,label,min_eq_left h]
  refine ⟨false,?_⟩
  rw [bot,Nat.cast_zero,zero_add,label,min_eq_right h]
  rfl

end Labels

theorem full (x : X) : Module.finrank ℝ (fderiv ℝ e x).range = 2 := by
  have hd : fderiv ℝ e x = e.toContinuousLinearMap := e.toContinuousLinearMap.fderiv
  rw [hd]
  exact (LinearMap.finrank_range_of_inj (f:=e.toLinearEquiv.toLinearMap) e.injective).trans
    (e.toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex)

theorem test (i : Bool) : ∃ x ∈ (univ : Set X),
    exponent ≤ OriginalAnalyticRankTests.rankOn e (V i) x + GPSharpness.cost i := by
  refine ⟨0,mem_univ _,?_⟩
  change exponent ≤ rk (fderiv ℝ e 0) (V i) + GPSharpness.cost i
  cases i
  · rw [bot,Nat.cast_zero,zero_add,GPSharpness.cost]
  rw [top,full,GPSharpness.cost,add_zero]
  exact_mod_cast GPSharpness.exponent_le

theorem ceil : ⌈exponent⌉₊ = 2 := by
  rw [Nat.ceil_eq_iff (by decide : (2 : ℕ) ≠ 0)]
  constructor
  · simpa using OriginalGPDarkLaw.big
  exact_mod_cast GPSharpness.exponent_le

end ConditionalPowers.GPProductRanks
