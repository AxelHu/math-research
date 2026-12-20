import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! Preserve shared slots under logarithmic extraction. The linear map
encodes the desired leading entries and the finite family of linear
functionals gives consecutive differences of the log scales. -/

noncomputable section
namespace RareLevels
open Filter Topology Finset

variable {E F I : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {L : E →ₗ[ℝ] F} {v : ℕ → E} {z : F}

theorem convergent_lift (h : Tendsto (fun n => L (v n)) atTop (𝓝 z)) :
    ∃ a : E, ∃ w : ℕ → E, L a = z ∧ (∀ n, L (w n) = L (v n)) ∧
      Tendsto w atTop (𝓝 a) := by
  have hz : z ∈ L.range := L.range.closed_of_finiteDimensional.mem_of_tendsto h
    (.of_forall fun n => LinearMap.mem_range_self L (v n))
  let z' : L.range := ⟨z,hz⟩
  obtain ⟨g,hg⟩ :=
    L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  have he (u : L.range) : L (g u) = u := by
    have hh : L.rangeRestrict (g u) = u := LinearMap.congr_fun hg u
    exact congrArg Subtype.val hh
  have ht : Tendsto (fun n => L.rangeRestrict (v n)) atTop (𝓝 z') :=
    tendsto_subtype_rng.mpr h
  exact ⟨g z',fun n => g (L.rangeRestrict (v n)),he z',fun n => he _,
    (g.continuous_of_finiteDimensional.tendsto z').comp ht⟩

variable [Fintype I] [Nonempty I] {T : I → E →ₗ[ℝ] ℝ}
variable [FiniteDimensional ℝ E]

theorem extract_scales (h : Tendsto (fun n => L (v n)) atTop (𝓝 z))
    (ht : ∀ i, Tendsto (fun n => T i (v n)) atTop atTop) :
    ∃ a b : E, L a = z ∧ L b = 0 ∧ ∑ i, T i a = 0 ∧ ∑ i, T i b = 1 ∧
      ∀ i, 0 < T i b := by
  obtain ⟨a,w,ha,hw,hw'⟩ := convergent_lift h
  have h₁ : ∀ᶠ n in atTop, ∀ i, T i (w n) < T i (v n) := by
    refine eventually_all.mpr fun i => ?_
    have hu : Tendsto (fun n => T i (w n)) atTop (𝓝 (T i a)) :=
      ((T i).continuous_of_finiteDimensional.tendsto a).comp hw'
    have hv := hu.eventually (gt_mem_nhds (show T i a < T i a+1 by linarith))
    exact (hv.and ((ht i).eventually (eventually_gt_atTop (T i a+1)))).mono
      fun _ hn => lt_trans hn.1 hn.2
  obtain ⟨n,hn⟩ := h₁.exists
  let k := v n - w n
  have hk : L k = 0 := by rw [show k = v n - w n from rfl,map_sub,hw,sub_self]
  have hk' (i : I) : 0 < T i k := by
    unfold k
    rw [map_sub]
    exact sub_pos.mpr (hn i)
  let s := ∑ i, T i k
  have hs : 0 < s := sum_pos (fun i _ => hk' i) univ_nonempty
  let b := s⁻¹ • k
  have hb : L b = 0 := by unfold b; rw [map_smul,hk,smul_zero]
  have hb' : ∑ i, T i b = 1 := by
    unfold b
    simp only [map_smul,smul_eq_mul,← mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  refine ⟨a - (∑ i, T i a) • b,b,?_,hb,?_,hb',?_⟩
  · rw [map_sub,map_smul,ha,hb,smul_zero,sub_zero]
  · simp only [map_sub,map_smul,smul_eq_mul,sum_sub_distrib,← mul_sum,hb',mul_one,sub_self]
  · intro i
    unfold b
    rw [map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr hs) (hk' i)

theorem interior_slots {x z θ t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : x+z = θ*t) :
    0 < (1+t)/2 ∧ (1+t)/2 ≤ 1 ∧ x/2+(z+θ)/2 = θ*((1+t)/2) := by
  constructor
  · linarith only [ht]
  constructor
  · linarith only [ht']
  · linarith only [h]

end RareLevels
