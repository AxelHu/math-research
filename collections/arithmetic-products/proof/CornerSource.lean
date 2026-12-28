import CornerUniform
import CornerHoles

/-! The critical exponent is the dimension of the actual source in the
product metric. Finiteness follows from the vector cover, positivity
from the Lipschitz projection in a touching direction. -/
noncomputable section
namespace CornerProjection
open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal NNReal MeasureTheory

namespace Ratio
variable (p : Ratio)

def square (n : ℕ) (w : Word n) : Set (ℝ × ℝ) :=
  {z | ∃ a ∈ p.dust, ∀ t, proj t z = p.start t n w + p.d^n * proj t a}

theorem square_size (n : ℕ) (w : Word n) :
    ediam (p.square n w) ≤ ENNReal.ofReal (p.d^n) := by
  apply Metric.ediam_le_of_forall_dist_le
  rintro z ⟨a,ha,he⟩ y ⟨b,hb,hf⟩
  have h (t) : proj t z - proj t y = p.d^n * (proj t a - proj t b) := by
    rw [he,hf,add_sub_add_left_eq_sub,mul_sub]
  have h₁ : z.1 - y.1 = p.d^n*(a.1-b.1) := by simpa [proj] using h 0
  have h₂ : z.2 - y.2 = p.d^n*(a.2-b.2) := by
    have hu := h 1
    unfold proj at hu
    linarith
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,h₁,h₂,abs_mul,abs_mul,abs_of_pos (pow_pos p.pos n)]
  exact max_le (mul_le_of_le_one_right (pow_nonneg p.pos.le _) (p.component_dist ha.1 hb.1))
    (mul_le_of_le_one_right (pow_nonneg p.pos.le _) (p.component_dist ha.2 hb.2))

theorem source_upper : μH[p.exponent 4] p.dust ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (p.d^n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one p.pos.le p.lt_one)
  have hc (n : ℕ) : p.dust ⊆ ⋃ w, p.square n w := by
    intro x hx
    obtain ⟨w,y,hy,he⟩ := p.vector_address hx n
    exact mem_iUnion.mpr ⟨w,y,hy,he⟩
  have bound := hausdorffMeasure_le_liminf_sum (ι:=Word)
    (p.exponent 4) p.dust _ ht p.square
    (Eventually.of_forall p.square_size) (Eventually.of_forall hc)
  have hp := p.exponent_pos (m:=4) (by decide)
  have hcost (n : ℕ) : ∑ w, ediam (p.square n w) ^ p.exponent 4 ≤ 1 := by
    refine (Finset.sum_le_sum (fun w _ =>
      ENNReal.rpow_le_rpow (p.square_size n w) hp.le)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin,nsmul_eq_mul,p.mass_scale,Nat.cast_pow]
    norm_num [ENNReal.mul_inv_cancel]
  have hlim := liminf_le_liminf (f := atTop) (Eventually.of_forall hcost)
  rw [liminf_const] at hlim
  exact bound.trans hlim

theorem source_positive : 0 < μH[p.exponent 4] p.dust := by
  let t := (1-2*p.d)/p.d
  let k : ℝ≥0 := ⟨1+|t|,by positivity⟩
  have hf : LipschitzWith k (proj t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (proj t x) (proj t y) ≤ (1+|t|) * dist x y
    rw [Real.dist_eq,show proj t x - proj t y = (x.1-y.1) + t*(x.2-y.2) by unfold proj; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,← Real.dist_eq,← Real.dist_eq,Prod.dist_eq,add_mul,one_mul]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
  have h := hf.hausdorffMeasure_image_le (p.exponent_pos (m:=4) (by decide)).le p.dust
  by_contra! he
  rw [nonpos_iff_eq_zero.mp he,mul_zero] at h
  exact p.contact_positive.not_ge h

theorem source_dimension : dimH p.dust = ENNReal.ofReal (p.exponent 4) := by
  have hp := (p.exponent_pos (m:=4) (by decide)).le
  rw [ENNReal.ofReal_eq_coe_nnreal hp]
  exact dimH_of_hausdorffMeasure_ne_zero_ne_top p.source_positive.ne'
    (p.source_upper.trans_lt ENNReal.one_lt_top).ne

end Ratio
end CornerProjection
