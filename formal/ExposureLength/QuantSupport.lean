import ExposureLength.BallMinimum
import ExposureLength.SupportNorm
import ExposureLength.PolarData

/-! Quantitative tilting in an arbitrary finite-dimensional real
normed space, without differentiability of the norm. -/

noncomputable section
namespace TangentChains.Depth

open Reduction Metric
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι]
    {K : Set E} {R : E → ℝ} {h g : E →ₗ[ℝ] ℝ} {x : E}
    {F : ι → E →ₗ[ℝ] ℝ} {t r M : ℝ}

theorem TiltData.support_bound (a : TiltData K R h g x F) (hr : 0 < r) (hm : 0 < M)
    (hb : ∀ p ∈ closedBall x r, ∀ i, |F i p| ≤ M) (ht : 0 < t) :
    ∃ q ∈ DualFace K R, ‖LinearMap.toContinuousLinearMap (q-g)‖ ≤ 2*t*M/r ∧
      ∃ y ∈ polar K R, y ∈ closedBall x r ∧ q y = 0 ∧ ∀ i, F i y < 0 := by
  let G := tilt g t F
  have h0 (i : ι) : G i x ≤ 0 := by
    change g x + t * F i x ≤ 0
    rw [a.support.zero,zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (a.nonpos i)
  obtain ⟨y,hy,hball,c,hc,he,hmin⟩ := ball_minimum hr a.mem h0 (a.descend t ht)
  have hpos : 0 ≤ g y := hy _ a.support.mem
  have hu (p : E) (hp : p ∈ closedBall x r) (i : ι) : G i p ≤ g p + t*M :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb _ hp i)) ht.le)
  have hc' : c ≤ t*M := hc.le.trans (mul_nonneg ht.le hm.le)
  obtain ⟨q,hq,hqy,hup⟩ := graph_bound hr a.mem a.support.zero hy hball hc' hmin he hu
  have hl : -(t*M) ≤ c := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have hi := mul_le_mul_of_nonneg_left (abs_le.mp (hb y hball i)).1 ht.le
    have hi' : g y + t * F i y ≤ c := he i
    linarith only [hpos,hi,hi']
  have hbound : t*M-c ≤ 2*t*M/r * r := by
    rw [div_mul_cancel₀ _ hr.ne']
    linarith only [hl]
  refine ⟨q,hq,norm_from_ball hr (by positivity) hbound hup,y,hy,hball,hqy,?_⟩
  intro i
  have hi : g y + t * F i y ≤ c := he i
  by_contra! hpos'
  exact hc.not_ge ((add_nonneg hpos (mul_nonneg ht.le hpos')).trans hi)

theorem TiltData.near_support (a : TiltData K R h g x F) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ DualFace K R, ‖LinearMap.toContinuousLinearMap (q-g)‖ < ε ∧
      ∃ y ∈ polar K R, 0 < h y ∧ q y = 0 ∧ ∀ i, F i y < 0 := by
  have ho : IsOpen {p : E | 0 < h p} :=
    isOpen_lt continuous_const h.continuous_of_finiteDimensional
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (x := x)
    (show 0 < h x from one_pos.trans_eq a.unit.symm))
  obtain ⟨M,hm,hb⟩ := finite_ball_bound x r hr F
  let t := ε * r / (4*M)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨q,hq,hn,y,hy,hball,he,hf⟩ := a.support_bound hr hm hb ht
  refine ⟨q,hq,hn.trans_lt ?_,y,hy,hu hball,he,hf⟩
  have h1 : 2*t*M/r = ε/2 := by unfold t; field_simp; ring
  exact h1.trans_lt (half_lt_self hε)

end TangentChains.Depth
