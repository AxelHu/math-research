import PeakFlat.SubunitRenyiOrders

/-! The actual good and bad cell groups can be bounded separately
without normalizing away their masses. -/
noncomputable section
namespace PeakFlat.SubunitPhaseGroups
open Finset
variable {I : Type*}

theorem subunit_group_mass_bound (B : Finset I) (p : I→ℝ) {q : ℝ}
    (hq : 0<q) (hq₁ : q<1) (hp : ∀ i∈B,0≤p i) :
    (∑ i∈B,p i^q)≤(B.card:ℝ)^(1-q)*(∑ i∈B,p i)^q := by
  by_cases h : B.Nonempty
  · have hB : 0<(B.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h)
    have hW : (∑ i∈B,(B.card:ℝ)⁻¹)=1 := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hB.ne']
    have hS : 0≤∑ i∈B,p i := Finset.sum_nonneg hp
    have H := (Real.concaveOn_rpow hq.le hq₁.le).le_map_sum (t:=B)
      (w:=fun _=>(B.card:ℝ)⁻¹) (p:=p) (fun _ _=>inv_nonneg.mpr hB.le) hW hp
    simp only [smul_eq_mul,←Finset.mul_sum,Real.mul_rpow (inv_nonneg.mpr hB.le) hS,
      Real.inv_rpow hB.le] at H
    have hU := mul_le_mul_of_nonneg_left H hB.le
    rw [←mul_assoc,mul_inv_cancel₀ hB.ne',one_mul,←Real.rpow_neg hB.le,←mul_assoc] at hU
    have e : (B.card:ℝ)*(B.card:ℝ)^(-q)=(B.card:ℝ)^(1-q) := by
      conv_lhs => lhs; rw [←Real.rpow_one (B.card:ℝ)]
      rw [←Real.rpow_add hB,sub_eq_add_neg]
    rwa [e] at hU
  · simp only [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg le_rfl _)

#print axioms subunit_group_mass_bound
end PeakFlat.SubunitPhaseGroups
