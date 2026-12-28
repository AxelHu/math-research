import CornerPrice

/-! Finite ball prices control length. On the projected four-piece system
they also control the critical measure, by repeating a cover on fine levels. -/
noncomputable section
namespace CornerProjection
open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal NNReal MeasureTheory

namespace Tent

theorem length (U : Tent) : volume U.region ≤ ENNReal.ofReal (U.cost 1) := by
  apply (measure_iUnion_fintype_le volume _).trans
  unfold cost
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (by linarith [U.pos i]) _)]
  apply Finset.sum_le_sum
  intro i _
  rw [Real.ball_eq_Ioo,Real.volume_Ioo,Real.rpow_one,
    show U.center i + U.radius i - (U.center i - U.radius i) = 2*U.radius i by ring]

def part (U : Tent) (E : Set ℝ) (i : U.Idx) := E ∩ ball (U.center i) (U.radius i)

theorem price_bound (U : Tent) (E : Set ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ i, ediam (U.part E i) ^ s ≤ ENNReal.ofReal (U.cost s) := by
  unfold cost
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (by linarith [U.pos i]) _)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (by linarith [U.pos i]) hs]
  apply ENNReal.rpow_le_rpow _ hs
  apply Metric.ediam_le_of_forall_dist_le
  rintro x ⟨_,hx⟩ y ⟨_,hy⟩
  exact (dist_triangle_right x y (U.center i)).trans (by
    linarith [(mem_ball.mp hx).le,(mem_ball.mp hy).le])

end Tent

namespace Ratio

variable (p : Ratio)

theorem price_level (n : ℕ) :
    (Fintype.card (Word n) : ℝ) * (p.d^n)^(p.exponent 4) = 1 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    ← Real.rpow_natCast_mul p.pos.le,mul_comm (n:ℝ),Real.rpow_mul_natCast p.pos.le,
    p.price (by decide : 0 < (4:ℕ))]
  push_cast
  rw [← mul_pow]
  norm_num

theorem image_price {t : ℝ} (U : Tent) (h : p.image t ⊆ U.region) :
    p.critical t ≤ ENNReal.ofReal (U.cost (p.exponent 4)) := by
  let E := p.image t
  let M := Metric.diam E
  let T (n : ℕ) := U.copies (p.start t n) (pow_pos p.pos n)
  let A (n : ℕ) (w : Word n) := p.atLevel t w '' E
  let V (n : ℕ) (z : Word n × U.Idx) := A n z.1 ∩
    ball ((T n).center z) ((T n).radius z)
  let r (n : ℕ) := ENNReal.ofReal (p.d^n*M)
  have ht : Tendsto r atTop (𝓝 0) := by
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one p.pos.le p.lt_one).mul_const M
    simpa using (ENNReal.continuous_ofReal.tendsto _).comp hl
  have he (n : ℕ) (z : Word n × U.Idx) : ediam (V n z) ≤ r n := by
    apply Metric.ediam_le_of_forall_dist_le
    rintro _ ⟨⟨x,hx,rfl⟩,_⟩ _ ⟨⟨y,hy,rfl⟩,_⟩
    rw [p.scaled_dist]
    exact mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem (p.compact_image t).isBounded hx hy) (pow_nonneg p.pos.le _)
  have hc (n : ℕ) : E ⊆ ⋃ z, V n z := by
    intro x hx
    obtain ⟨w,y,hy,rfl⟩ := p.decompose t hx n
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h hy)
    refine mem_iUnion.mpr ⟨(w,i),⟨y,hy,rfl⟩,?_⟩
    change dist (p.start t n w + p.d^n*y)
      (p.start t n w + p.d^n*U.center i) < p.d^n*U.radius i
    rw [Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
      abs_of_pos (pow_pos p.pos n),← Real.dist_eq]
    exact mul_lt_mul_of_pos_left hi (pow_pos p.pos n)
  have bound := hausdorffMeasure_le_liminf_sum (ι:=fun n => Word n × U.Idx)
    (p.exponent 4) E r ht V (Eventually.of_forall he) (Eventually.of_forall hc)
  have hp := p.exponent_pos (m:=4) (by decide)
  have hcost (n : ℕ) :
      ∑ z, ediam (V n z) ^ p.exponent 4 ≤ ENNReal.ofReal (U.cost (p.exponent 4)) := by
    have hu := (T n).price_bound E hp.le
    have hn : (T n).cost (p.exponent 4) = U.cost (p.exponent 4) := by
      unfold T
      rw [Tent.cost_copies,← mul_assoc,p.price_level,one_mul]
    rw [hn] at hu
    refine le_trans ?_ hu
    refine Finset.sum_le_sum fun z _ => ENNReal.rpow_le_rpow (ediam_mono ?_) hp.le
    rintro _ ⟨⟨y,hy,rfl⟩,hz⟩
    exact ⟨p.level_mem _ _ hy,hz⟩
  have hlim := liminf_le_liminf (f := atTop) (Eventually.of_forall hcost)
  rw [liminf_const] at hlim
  exact bound.trans hlim

end Ratio
end CornerProjection
