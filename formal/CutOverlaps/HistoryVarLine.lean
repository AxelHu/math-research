import CutOverlaps.HistoryVarObserve

/-! Below both the ambient cap and the full-map rate there is at
most one obstructing quotient. Hence a minimizing plane exists even
for a dependent law without a cut hypothesis. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

variable {p : Law A} {t : ℝ}

namespace Law

theorem line (pos : 0 < p.chi a) (cap : t ≤ 2) (bot : t ≤ p.score a b ⊥)
    (low : p.score a b V < t) : finrank ℝ V = 1 := by
  have nz : V ≠ ⊥ := fun eq => (eq ▸ low : p.score a b ⊥ < t).not_ge bot
  have positive := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr nz)
  have le : (finrank ℝ V:ℝ) ≤ p.score a b V :=
    le_add_of_nonneg_right (div_nonneg (p.rate_nn _) pos.le)
  have small : finrank ℝ V < 2 := by exact_mod_cast le.trans_lt (low.trans_le cap)
  omega

theorem unique (pos : 0 < p.chi a) (cap : t ≤ 2) (bot : t ≤ p.score a b ⊥)
    (hV : p.score a b V < t) (hU : p.score a b U < t) : V = U := by
  have rV := line pos cap bot hV
  have rU := line pos cap bot hU
  by_contra ne
  have zero : V ⊓ U = ⊥ := by
    by_contra nz
    have lt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr nz)
    have le := Submodule.finrank_mono (inf_le_left (a := V) (b := U))
    have e : V ⊓ U = V := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    have f : V ⊓ U = U := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
    exact ne (e.symm.trans f)
  have recover := div_le_div_of_nonneg_right (p.recover a b zero) pos.le
  rw [add_div] at recover
  simp only [score,rV,rU,finrank_bot,Nat.cast_zero,Nat.cast_one,zero_add] at hV hU bot
  linarith only [recover,hV,hU,bot,cap]

theorem least (b : A → ℂ) (pos : 0 < p.chi a) :
    ∃ V, ∀ U, p.score a b V ≤ p.score a b U := by
  let t := min 2 (p.score a b ⊥)
  by_cases h : ∃ V, p.score a b V < t
  · obtain ⟨V,hV⟩ := h
    refine ⟨V,fun U => ?_⟩
    by_cases hU : p.score a b U < t
    · rw [unique pos (min_le_left _ _) (min_le_right _ _) hV hU]
    exact hV.le.trans (le_of_not_gt hU)
  push Not at h
  rcases le_total 2 (p.score a b ⊥) with l|l
  · refine ⟨⊤,fun U => ?_⟩
    rw [score_plane]
    exact (min_eq_left l).symm.le.trans (h U)
  exact ⟨⊥,fun U => (min_eq_right l).symm.le.trans (h U)⟩

end Law

end CutOverlaps.History.Sets.Variation
