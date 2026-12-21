import ReflectedPins.FinalBlock

/-! The maximal deficit argument on a finite set, including isolated centres, with an explicit error. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


def chargeCost (n : ℕ) (p q E C r : ℝ) :=
  blockCost n p q E C r + C*(1+(C+E+blockCost n p q E C r)/rate p q)

namespace Rows

variable {n b u v : ℕ} {p q E C r : ℝ} (R : Rows n p q E)

include R in
theorem floor_nn (g : Gain p q C r) : 0 ≤ floorCost p q C r := by
  have hh := R.flat_pos g
  have hs := g.openGap
  have hp := g.charge
  unfold floorCost weightCost
  positivity

include R in
theorem block_nn (g : Gain p q C r) : 0 ≤ blockCost n p q E C r := by
  have hh := R.floor_nn g
  have he := R.pos
  unfold blockCost
  positivity

include R in
theorem base_cost (g : Gain p q C r) : blockCost n p q E C r ≤ chargeCost n p q E C r := by
  have hh := R.block_nn g
  have hq := g.pos
  have hp := g.charge
  have he := R.pos
  exact le_add_of_nonneg_right (by positivity)

theorem cross (g : Gain p q C r) (peak : R.Peak C b)
    (pay : R.loss C b ≤ C*R.M v-R.early v+blockCost n p q E C r)
    (far : ∀ w ∈ R.S, w < v → 2*w ≤ v) :
    R.loss C b ≤ chargeCost n p q E C r := by
  let s := R.S.filter fun i => i < v
  by_cases hs : s.Nonempty
  · let w := s.max' hs
    have hw := max'_mem s hs
    have hw' : w ∈ R.S ∧ w < v := mem_filter.mp hw
    have he : R.M v = R.M w+1 := by
      have ht : s = R.S.filter (fun i => i ≤ w) := by
        ext i
        constructor
        · intro hi
          exact mem_filter.mpr ⟨(mem_filter.mp hi).1,le_max' s _ hi⟩
        · intro hi
          obtain ⟨hi,hi'⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨hi,hi'.trans_lt hw'.2⟩
      change (s.card:ℝ) = _
      rw [ht,R.right_count hw'.1]
    have hh := R.early_mono (far w hw'.1 hw'.2)
    have ha : R.z w+rate p q*w ≤ R.early (2*w)+E := R.entry (R.stop w hw'.1)
    have hx := peak.2 w hw'.1
    have hb : (w:ℝ) ≤ (C+E+blockCost n p q E C r)/rate p q := by
      apply (le_div_iff₀ g.pos).mpr
      rw [he] at pay
      unfold loss at hx pay
      linarith only [pay,hx,ha,hh]
    have hm : R.M v ≤ 1+(C+E+blockCost n p q E C r)/rate p q :=
      by linarith only [he,hb,R.count_le w]
    unfold chargeCost
    linarith only [pay,R.early_nn v,mul_le_mul_of_nonneg_left hm g.charge]
  · have he : R.M v = 0 := by
      change (s.card:ℝ) = _
      rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
    rw [he,mul_zero] at pay
    linarith only [pay,R.early_nn v,R.base_cost g]

theorem peak_bound (g : Gain p q C r) (hc : R.Gap C r) (peak : R.Peak C b) :
    R.loss C b ≤ chargeCost n p q E C r := by
  rcases R.split g.charge g.pos.le peak with h|⟨v,hv,hvb,hbv,h,hw⟩
  · have hh := R.block g hc peak.1 le_rfl h (Nat.zero_le b) (by omega) (.inl rfl)
    exact R.cross g peak hh (by intro w _ he;omega)
  · have h₁ : shift b v ≤ b := by unfold shift;omega
    have h₂ : b-shift b v ≤ v := by unfold shift;omega
    have hh := R.block g hc peak.1 h₁ h hvb h₂ (.inr ⟨v,hv,hvb,rfl⟩)
    exact R.cross g peak hh hw

theorem finite_charge (g : Gain p q C r) (hc : R.Gap C r) (hu : u ∈ R.S) :
    C*R.M u ≤ R.z u+chargeCost n p q E C r := by
  obtain ⟨b,hb,hh⟩ := exists_max_image R.S (R.loss C) ⟨u,hu⟩
  have hk := (hh u hu).trans (R.peak_bound g hc (b:=b) ⟨hb,hh⟩)
  unfold loss at hk
  linarith only [hk]

end Rows

end ReflectedPins
