import ReflectedPins.Density

/-! Either all the reflected prefix is available, or the earlier active indices are genuinely far. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


namespace Rows

variable {n b : ℕ} {p q E C : ℝ} (R : Rows n p q E)

/-- The second case includes a last centre isolated from all earlier
ones. Its transport length is zero and the prefix estimate still holds. -/
theorem split (hc : 0 ≤ C) (hq : 0 ≤ rate p q) (peak : R.Peak C b) :
    R.Dense C b b ∨ ∃ v ∈ R.S, v ≤ b ∧ b ≤ 2*v ∧ R.Dense C b (shift b v) ∧
      ∀ w ∈ R.S, w < v → 2*w ≤ v := by
  have hb := peak.1
  let s := R.S.filter fun v => v ≤ b ∧ b ≤ 2*v
  have hs : s.Nonempty := ⟨b,mem_filter.mpr ⟨hb,le_rfl,by omega⟩⟩
  let v := s.min' hs
  have hv : v ∈ R.S ∧ v ≤ b ∧ b ≤ 2*v := mem_filter.mp (min'_mem s hs)
  have one (i : ℕ) (_ : i ∈ R.S) (h : v ≤ i) (h' : i ≤ b) :
      R.z i+rate p q*((b:ℝ)-i) ≤ R.z b+4*E := by
    linarith only [R.near hb h' (by omega),R.pos]
  by_cases h : ∃ w ∈ R.S, w < v ∧ v ≤ 2*w
  · obtain ⟨w,hw,hwv,hw'⟩ := h
    have hb' : 2*w < b := by
      by_contra! ht
      exact hwv.not_ge (min'_le s w (mem_filter.mpr ⟨hw,hwv.le.trans hv.2.1,ht⟩))
    left
    apply R.dense_of hb hc hq hw (hwv.le.trans hv.2.1)
      (by unfold shift;omega) _ peak
    intro i hi h₁ h₂
    rcases le_total v i with hx|hx
    · exact one i hi hx h₂
    · linarith only [R.near hb hv.2.1 hv.2.2,R.near hv.1 hx (by omega)]
  · right
    refine ⟨v,hv.1,hv.2.1,hv.2.2,R.dense_of hb hc hq hv.1 hv.2.1 le_rfl one peak,?_⟩
    intro w hw hw'
    exact (lt_of_not_ge fun he => h ⟨w,hw,hw',he⟩).le

end Rows

end ReflectedPins
