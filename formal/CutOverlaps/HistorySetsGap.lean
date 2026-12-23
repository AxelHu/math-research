import CutOverlaps.HistorySetsPositive
import CutOverlaps.HistorySetsSemigroup

/-! The residual scalar obstruction refers only to the actual
Hausdorff dimension and pressure in the original coordinate. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure DistinctPressure.Pressure.Covers
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}
variable {E : Finset (Function.End Ω)} {D : ℝ}

def Gap (F : OpenFamily Ω f) (K : Set ℂ) (D : ℝ) : Prop :=
  let h := (dimH K).toReal
  0 < h ∧ h < D ∧ 0 < pressure K F h

namespace Core
variable (c : Core F K)
include c

theorem smaller (shape : Shape Ω f D) (hs : 0 ≤ s) (zero : pressure K F s = 0)
    (bad : ¬ Result K (min D s)) : dimH K < ENNReal.ofReal (min D s) := by
  by_contra! ge
  apply bad
  apply c.of_lower shape hs zero
  intro t ht cap pos
  have lt : t < s := by
    by_contra! le
    exact pos.not_ge ((c.strict.antitoneOn hs ht.le le).trans_eq zero)
  exact (ENNReal.ofReal_le_ofReal (le_min cap.le lt.le)).trans ge

theorem gap_iff (shape : Shape Ω f D) (hs : 0 ≤ s) (zero : pressure K F s = 0) :
    Gap F K D ↔ ¬ Result K (min D s) := by
  have nn := le_min shape.positive.le hs
  constructor
  · rintro ⟨_,low,pos⟩ done
    rw [done.1.1,ENNReal.toReal_ofReal nn] at low pos
    have lt := (min_lt_iff.mp low).resolve_left (lt_irrefl _)
    rw [min_eq_right lt.le,zero] at pos
    exact lt_irrefl _ pos
  intro bad
  have le := c.smaller shape hs zero bad
  have h := (ENNReal.toReal_lt_toReal (ne_of_lt (le.trans ENNReal.ofReal_lt_top))
    ENNReal.ofReal_ne_top).mpr le
  rw [ENNReal.toReal_ofReal nn] at h
  obtain ⟨cap,lt⟩ := lt_min_iff.mp h
  exact ⟨c.pos_real shape,cap,c.positive_below ENNReal.toReal_nonneg lt zero⟩

theorem no_gap (shape : Shape Ω f D) (no : ¬ Gap F K D) :
    ∃! s : ℝ, 0 ≤ s ∧ pressure K F s = 0 ∧ Result K (min D s) := by
  obtain ⟨s,⟨hs,zero⟩,unique⟩ := c.root
  exact ⟨s,⟨hs,zero,not_not.mp (no ∘ (c.gap_iff shape hs zero).mpr)⟩,
    fun x hx => unique x ⟨hx.1,hx.2.1⟩⟩

end Core

end CutOverlaps.History.Sets
