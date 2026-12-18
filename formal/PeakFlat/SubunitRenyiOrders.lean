import PeakFlat.FiniteRenyiOrders

/-! Orders between zero and one lie between Shannon entropy and
the logarithm of the occupied cell count. -/
noncomputable section
namespace PeakFlat.SubunitRenyiOrders
open Finset Set
open PeakFlat.FiniteRenyiOrders PeakFlat.EntropyBarrier
variable {I : Type*}

theorem shannon_le_subunit_renyi (B : Finset I) (p : I→ℝ) {q : ℝ} (hq : q<1)
    (hp : ∀ i∈B,0<p i) (hm : ∑ i∈B,p i=1) :
    entropy B p≤renyi B p q := by
  have hζ : 0<1-q := sub_pos.mpr hq
  have H := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t:=B) (w:=p)
    (p:=fun i=>(p i)^(q-1)) (fun i hi=>(hp i hi).le) hm
    (fun i hi=>Real.rpow_pos_of_pos (hp i hi) _)
  have hS : (∑ i∈B,p i • (p i)^(q-1))=∑ i∈B,(p i)^q := by
    apply sum_congr rfl
    intro i hi
    rw [smul_eq_mul]
    calc
      _ = (p i)^((1:ℝ))*(p i)^(q-1) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add (hp i hi),show 1+(q-1)=q by ring]
  have hL : (∑ i∈B,p i • Real.log ((p i)^(q-1)))=(q-1)*∑ i∈B,p i*Real.log (p i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [smul_eq_mul,Real.log_rpow (hp i hi)]
    ring
  rw [hS,hL] at H
  unfold renyi entropy
  rw [show -Real.log (∑ i∈B,p i^q)/(q-1)=Real.log (∑ i∈B,p i^q)/(1-q) by
    rw [show 1-q=-(q-1) by ring,div_neg,neg_div]]
  apply (le_div_iff₀ hζ).mpr
  nlinarith only [H]

theorem subunit_renyi_le_log_card (B : Finset I) (p : I→ℝ) {q : ℝ} (hq : 0<q) (hq₁ : q<1)
    (hp : ∀ i∈B,0<p i) (hm : ∑ i∈B,p i=1) :
    renyi B p q≤Real.log B.card := by
  have hB : 0<(B.card:ℝ) := by
    by_contra! h
    have hc : B.card=0 := Nat.le_zero.mp (by exact_mod_cast h)
    rw [Finset.card_eq_zero.mp hc,Finset.sum_empty] at hm
    exact zero_ne_one hm
  have hW : (∑ i∈B,(B.card:ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hB.ne']
  have H := (Real.concaveOn_rpow hq.le hq₁.le).le_map_sum (t:=B)
    (w:=fun _=>(B.card:ℝ)⁻¹) (p:=p) (fun _ _=>inv_nonneg.mpr hB.le) hW (fun i hi=>(hp i hi).le)
  simp only [smul_eq_mul,←mul_sum,hm,mul_one,Real.inv_rpow hB.le] at H
  have hU := mul_le_mul_of_nonneg_left H hB.le
  rw [←mul_assoc,mul_inv_cancel₀ hB.ne',one_mul,←Real.rpow_neg hB.le] at hU
  have hCap : (∑ i∈B,(p i)^q)≤(B.card:ℝ)^(1-q) := by
    refine hU.trans_eq ?_
    conv_lhs => lhs; rw [←Real.rpow_one (B.card:ℝ)]
    rw [←Real.rpow_add hB,sub_eq_add_neg]
  have hLog := Real.log_le_log (positive_power_mass B p q hp hm) hCap
  rw [Real.log_rpow hB] at hLog
  unfold renyi
  rw [show -Real.log (∑ i∈B,p i^q)/(q-1)=Real.log (∑ i∈B,p i^q)/(1-q) by
    rw [show 1-q=-(q-1) by ring,div_neg,neg_div]]
  exact (div_le_iff₀ (sub_pos.mpr hq₁)).mpr (by linarith only [hLog])

#print axioms shannon_le_subunit_renyi
#print axioms subunit_renyi_le_log_card
end PeakFlat.SubunitRenyiOrders
