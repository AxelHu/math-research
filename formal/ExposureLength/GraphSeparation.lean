import ExposureLength.FacePolar

/-! Separate the linear graph over a cone from an open product
of a ball and a translated negative orthant. Test on the closed
product by continuity. -/

noncomputable section
namespace TangentChains.Depth

open Metric
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {x : E} {r c : ℝ}

def below (ι : Type*) (c : ℝ) : Set (ι → ℝ) := {w | ∀ i, w i < c}

theorem below_open (ι : Type*) [Fintype ι] (c : ℝ) : IsOpen (below ι c) := by
  simp only [below,Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const

theorem below_convex (ι : Type*) (c : ℝ) : Convex ℝ (below ι c) := by
  intro u hu v hv a b ha hb he i
  change a * u i + b * v i < c
  rcases ha.eq_or_lt with hz|hz
  · rw [← hz,zero_add] at he
    rw [← hz,zero_mul,zero_add,he,one_mul]
    exact hv i
  have ht := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu i) hz)
    (mul_le_mul_of_nonneg_left (hv i).le hb)
  rwa [← add_mul,he,one_mul] at ht

theorem closed_box {L : E × (ι → ℝ) →L[ℝ] ℝ} (hr : 0 < r)
    (ht : ∀ w ∈ ball x r ×ˢ below ι c, L w < 0)
    (p : E) (hp : p ∈ closedBall x r) (u : ι → ℝ) (hu : ∀ i, u i ≤ c) :
    L (p,u) ≤ 0 := by
  have hh (z : E) (hz : z ∈ ball x r) : L (z,u) ≤ 0 := by
    let v (t : ℝ) (i : ι) := u i + t
    have hv : Continuous v := continuous_pi fun i => continuous_const.add continuous_id
    have hm : Set.Iio (0 : ℝ) ⊆ {t : ℝ | L (z,v t) ≤ 0} := by
      intro t ht'
      exact (ht (z,v t) ⟨hz,fun i => (add_lt_of_neg_right _ ht').trans_le (hu i)⟩).le
    have h0 : (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) := by simp only [closure_Iio,Set.mem_Iic,le_refl]
    have hl : L (z,v 0) ≤ 0 := closure_minimal hm
      (isClosed_le (L.continuous.comp (continuous_const.prodMk hv)) continuous_const) h0
    simpa [v] using hl
  rw [← closure_ball x hr.ne'] at hp
  exact closure_minimal (t := {z | L (z,u) ≤ 0}) hh
    (isClosed_le (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const) hp

end TangentChains.Depth
