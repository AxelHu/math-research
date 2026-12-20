import ExposureLength.PolarSupport
import ExposureLength.PolarStrict

/-! Positive pivots force a direction strictly decreasing every
form in a small tilted list. This is used at an arbitrary missing
direction of the polar. -/

noncomputable section
namespace TangentChains.Depth

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {K : Set E} {R : E → ℝ} {F : ι → E →ₗ[ℝ] ℝ}
    {x : E} {g h : E →ₗ[ℝ] ℝ} {z : ι → E}

def tilt (g : E →ₗ[ℝ] ℝ) (t : ℝ) (F : ι → E →ₗ[ℝ] ℝ) (i : ι) :=
  g + t • F i

theorem tilt_average (a : ι → ℝ) (ha : a ∈ stdSimplex ℝ ι) (g : E →ₗ[ℝ] ℝ)
    (t : ℝ) (F : ι → E →ₗ[ℝ] ℝ) (p : E) :
    average (tilt g t F) a p = g p + t * average F a p := by
  rw [average_eval,average_eval]
  simp only [tilt,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,← Finset.sum_mul,ha.2,one_mul]
  rw [Finset.mul_sum]
  exact congrArg (g p + ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem pivot_average (he : Columns F z) (a : ι → ℝ) (i : ι) :
    average F a (z i) = a i := by
  rw [average_eval,Finset.sum_eq_single i]
  · rw [he,if_pos rfl,mul_one]
  · intro j _ hj
    rw [he,if_neg hj.symm,mul_zero]
  simp

theorem strict_descent (hc : ConeHyp K) (hx : x ∈ polar K R)
    (hg : MinimalSupport K R x g)
    (hz : ∀ p ∈ zeros K R, ∀ i, F i p = 0) (hf : ∀ i, F i x ≤ 0)
    (hp : ∀ i, z i ∈ sectionPos K g h) (he : Columns F z)
    {t : ℝ} (ht : 0 < t) :
    ∃ y ∈ K, ∀ i, tilt g t F i y < 0 := by
  by_contra! hn
  obtain ⟨a,ha,ha'⟩ := multiplier hc (tilt g t F) hn
  let q := average (tilt g t F) a
  have hq : q ∈ DualFace K R := by
    intro p hpk
    refine ⟨by unfold q; rw [average_eval]; exact ha' p hpk,fun hv => ?_⟩
    unfold q
    rw [tilt_average a ha,(hg.mem _ hpk).2 hv,average_vanish a hz p ⟨hpk,hv⟩,
      mul_zero,add_zero]
  have h0 : q x = 0 := by
    refine le_antisymm ?_ (hx _ hq)
    unfold q
    rw [tilt_average a ha,hg.zero,zero_add,average_eval]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (ha.1 j) (hf j))
  have hv (i : ι) : a i = 0 := by
    have hi := hg.minimal q hq h0 _ (polar_mem (hp i).1) (hp i).2.2
    unfold q at hi
    rw [tilt_average a ha,(hp i).2.2,zero_add,pivot_average he] at hi
    exact (mul_eq_zero.mp hi).resolve_left ht.ne'
  have hw := ha.2
  simp [hv] at hw

end TangentChains.Depth
