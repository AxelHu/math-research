import ReflectedPins.GainRows

/-! Keeping two coefficients separate. The charge is C, whereas the shifted density uses D. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

variable {n b v d k : ℕ} {p q E C D r s t : ℝ} (R : Rows n p q E)

/-- Extra reward along a near interval. For the integer improvement
the difference C-D equals twice the allowed angular rounding gain. -/
def Slope (C D : ℝ) :=
  ∀ {b v}, b ∈ R.S → v ≤ b → b ≤ 2*v →
    R.z v+rate p q*((b:ℝ)-v)+(C-D)*(R.M b-R.M v) ≤ R.z b+2*E

theorem lift_density (hb : b ∈ R.S) (hc : 0 ≤ D) (hq : 0 ≤ rate p q)
    (hv : v ∈ R.S) (hvb : v ≤ b) (hd : d ≤ shift b v)
    (paid : ∀ i ∈ R.S, v ≤ i → i ≤ b →
      R.z i+rate p q*((b:ℝ)-i)+(C-D)*(R.M b-R.M i) ≤ R.z b+4*E)
    (peak : R.Peak C b) : R.Dense D b d := by
  intro k hk
  let s := R.S.filter fun i => v ≤ i ∧ i ≤ b ∧ k < shift b i
  have hs : s.Nonempty := ⟨v,mem_filter.mpr ⟨hv,le_rfl,hvb,hk.trans_le hd⟩⟩
  let u := s.max' hs
  obtain ⟨hu,hvu,hbu,hk'⟩ := mem_filter.mp (max'_mem s hs)
  have hh : R.M b-R.M u ≤ (R.stations b k).card := by
    apply R.station_count hb hu
    intro i hi h hi'
    exact le_of_not_gt fun hh => h.not_ge
      (le_max' s i (mem_filter.mpr ⟨hi,hvu.trans h.le,hi',hh⟩))
  have he := peak.2 _ hu
  unfold loss at he
  have h : (k:ℝ) ≤ 2*((b:ℝ)-u) := by
    have hx : (k:ℝ) ≤ shift b u := Nat.cast_le.mpr hk'.le
    rwa [shift,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hbu] at hx
  linarith only [mul_le_mul_of_nonneg_left h hq,mul_le_mul_of_nonneg_left hh hc,he,
    paid _ hu hvu hbu]

/-- The second case includes a last centre isolated from all earlier
ones. Its transport length is zero and the prefix estimate still holds. -/
theorem lift_split (slope : R.Slope C D) (hc : 0 ≤ D) (hq : 0 ≤ rate p q) (peak : R.Peak C b) :
    R.Dense D b b ∨ ∃ v ∈ R.S, v ≤ b ∧ b ≤ 2*v ∧ R.Dense D b (shift b v) ∧
      ∀ w ∈ R.S, w < v → 2*w ≤ v := by
  have hb := peak.1
  let s := R.S.filter fun v => v ≤ b ∧ b ≤ 2*v
  have hs : s.Nonempty := ⟨b,mem_filter.mpr ⟨hb,le_rfl,by omega⟩⟩
  let v := s.min' hs
  have hv : v ∈ R.S ∧ v ≤ b ∧ b ≤ 2*v := mem_filter.mp (min'_mem s hs)
  have one (i : ℕ) (_ : i ∈ R.S) (h : v ≤ i) (h' : i ≤ b) :
      R.z i+rate p q*((b:ℝ)-i)+(C-D)*(R.M b-R.M i) ≤ R.z b+4*E := by
    linarith only [slope hb h' (by omega),R.pos]
  by_cases h : ∃ w ∈ R.S, w < v ∧ v ≤ 2*w
  · obtain ⟨w,hw,hwv,hw'⟩ := h
    have hb' : 2*w < b := by
      by_contra! ht
      exact hwv.not_ge (min'_le s w (mem_filter.mpr ⟨hw,hwv.le.trans hv.2.1,ht⟩))
    left
    apply R.lift_density hb hc hq hw (hwv.le.trans hv.2.1)
      (by unfold shift;omega) _ peak
    intro i hi h₁ h₂
    rcases le_total v i with hx|hx
    · exact one i hi hx h₂
    · linarith only [slope hb hv.2.1 hv.2.2,slope hv.1 hx (by omega)]
  · right
    refine ⟨v,hv.1,hv.2.1,hv.2.2,R.lift_density hb hc hq hv.1 hv.2.1 le_rfl one peak,?_⟩
    intro w hw hw'
    exact (lt_of_not_ge fun he => h ⟨w,hw,hw',he⟩).le

end Rows

end ReflectedPins
