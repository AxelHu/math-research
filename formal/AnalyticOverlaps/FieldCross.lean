import AnalyticOverlaps.FieldTangent

/-!
# Two unequal steps and the mixed term

An exact identity expresses the defect of commutation as a product
of step sizes times a difference of divided differences. First-order
control on each sequence is enough, regardless of the ratio of the
two step sizes.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {Ω : Set ℂ} {A B : MapSeq} {T S : ℕ → ℂ} {f g : ℂ → ℂ}

def cross (A B : MapSeq) (T S : ℕ → ℂ) (j : ℕ) (z : ℂ) :=
  (B j (A j z) - A j (B j z)) / (T j * S j)

lemma defect_identity (A B : MapSeq) (T S : ℕ → ℂ) (j : ℕ) (z : ℂ) :
    cross A B T S j z =
      velocity A T j z * dslope (velocity B S j) z (A j z) -
      velocity B S j z * dslope (velocity A T j) z (B j z) := by
  have h₁ := sub_smul_dslope (velocity B S j) z (A j z)
  have h₂ := sub_smul_dslope (velocity A T j) z (B j z)
  rw [smul_eq_mul] at h₁ h₂
  change _ = (A j z - z) / T j * _ - (B j z - z) / S j * _
  rw [div_mul_eq_mul_div, h₁, div_mul_eq_mul_div, h₂]
  simp only [cross, velocity, div_eq_mul_inv, mul_inv_rev]
  ring

lemma Tangent.cross_limit (ha : Tangent Ω A T f) (hb : Tangent Ω B S g)
    (ho : IsOpen Ω) {x : ℂ} (hx : x ∈ Ω) :
    Tendsto (fun p : ℕ × ℂ => cross A B T S p.1 p.2) (moving x) (𝓝 (bracket f g x)) := by
  have af := ha.normalized ho
  have bf := hb.normalized ho
  have h₁ := bf.divided ho hx tendsto_fst tendsto_snd ((ha.identity ho).joint ho hx)
  have h₂ := af.divided ho hx tendsto_fst tendsto_snd ((hb.identity ho).joint ho hx)
  refine (((af.joint ho hx).mul h₁).sub ((bf.joint ho hx).mul h₂)).congr ?_
  intro p
  exact (defect_identity A B T S p.1 p.2).symm

end AnalyticOverlaps.Field
