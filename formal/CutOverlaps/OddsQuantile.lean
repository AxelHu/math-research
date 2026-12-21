import CutOverlaps.OddsForecast

/-! A finite-atom quantile bound. The running mass
is compared with the mass at the largest remaining
coordinate, so ties of any cardinality are allowed. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Odds

theorem increment {a p z : ℝ} (a0 : 0 ≤ a) (p0 : 0 ≤ p) (below : a+p ≤ z) :
    2*Real.sqrt a + p/Real.sqrt z ≤ 2*Real.sqrt (a+p) := by
  rcases p0.eq_or_lt with eq|pos
  · simp [←eq]
  have l := Real.sqrt_le_sqrt (le_add_of_nonneg_right pos.le : a ≤ a+p)
  have r := Real.sqrt_le_sqrt below
  have hz := Real.sqrt_pos.mpr ((add_pos_of_nonneg_of_pos a0 pos).trans_le below)
  rw [←le_sub_iff_add_le',div_le_iff₀ hz]
  have h : Real.sqrt a + Real.sqrt (a+p) ≤ 2*Real.sqrt z := by linarith only [l,r]
  nlinarith only [Real.sq_sqrt a0,Real.sq_sqrt (add_nonneg a0 pos.le),
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr l)]

variable {Ω : Type*} [Fintype Ω]

theorem quantile (w U F : Ω → ℝ) (pos : ∀ x, 0 ≤ w x)
    (low : ∀ x, ∑ y ∈ univ.filter (fun y => U y ≤ U x), w y ≤ F x)
    (T : Finset Ω) :
    ∑ x ∈ T, w x/Real.sqrt (F x) ≤ 2*Real.sqrt (∑ x ∈ T, w x) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with empty|live
    · simp [empty]
    obtain ⟨x,hx,top⟩ := T.exists_max_image U live
    have le : (∑ y ∈ T, w y) ≤ F x :=
      (sum_le_sum_of_subset_of_nonneg (show T ⊆ univ.filter (fun y => U y ≤ U x)
        from fun y hy => mem_filter.mpr ⟨mem_univ y,top y hy⟩) (fun y _ _ => pos y)).trans (low x)
    rw [←sum_erase_add T _ hx,←sum_erase_add T w hx]
    exact (add_le_add (ih _ (erase_ssubset hx)) le_rfl).trans
      (increment (sum_nonneg fun i _ => pos i) (pos x) ((sum_erase_add T w hx).le.trans le))

end CutOverlaps.Dictionary.Odds
