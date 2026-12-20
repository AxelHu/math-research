import ExposureLength.PairUniform

/-! One pivot removes a direction among the perturbations. A
fresh supporting form keeps the correct sign on the smaller face. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


variable {a : E →ₗ[ℝ] ℝ} {S : Set E} {u : E →L[ℝ] ℝ} {z : E}

theorem local_of_control (hd : ¬drift K) (ha : a ∈ DualPos K)
    (hu : u ∈ admissible K S a) (hz : u z ≠ 0)
    (hi : ∀ b ∈ DualPos K, control K (insert z S) b) :
    ∃ C, u ∈ interior (domain K S a C) := by
  obtain ⟨c,hc,hb⟩ := no_drift (b := u.toLinearMap) hd ha hu.2
  let b := (c+1) • a - u.toLinearMap
  have he (x : E) : b x = (c+1)*a x - u x := rfl
  have hle (x) (hx : x ∈ K) : a x ≤ b x := by
    have hux : u x ≤ c * a x := hb x hx
    rw [he]
    linarith only [hux]
  have hbp : b ∈ DualPos K := fun x hx => (ha x hx).trans (hle x hx)
  obtain ⟨C,_,hC⟩ := hi b hbp
  let t (w : E →L[ℝ] ℝ) := w z / u z
  let r (w : E →L[ℝ] ℝ) := w - t w • u
  have ht : Continuous t := (ContinuousLinearMap.apply ℝ ℝ z).continuous.div_const _
  have hr : Continuous r := continuous_id.sub (ht.smul continuous_const)
  let W := {w | t w < 2 ∧ C * ‖r w‖ < t w}
  have ho : IsOpen W := (isOpen_lt ht continuous_const).inter
    (isOpen_lt (continuous_const.mul hr.norm) ht)
  have huW : u ∈ W := by
    have ht' : t u = 1 := div_self hz
    simp [W,r,ht']
  refine ⟨2*(c+1),mem_interior.mpr ⟨W,?_,ho,huW⟩⟩
  intro w hw hw' x hx
  have hl : r w ∈ admissible K (insert z S) b := by
    constructor
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl|hy
      · simp [r,t,div_mul_cancel₀ _ hz]
      simp [r,hu.1 y hy,hw'.1 y hy]
    intro y hy hy'
    have hay := le_antisymm ((hle y hy).trans_eq hy') (ha y hy)
    have huy : u y = 0 := by
      rw [he,hay,mul_zero,zero_sub] at hy'
      exact neg_eq_zero.mp hy'
    simpa only [r,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      huy,smul_zero,sub_zero] using hw'.2 y hy hay
  have hh := (hC (r w) hl x hx).trans (mul_le_mul_of_nonneg_right hw.2.le (hbp _ hx))
  change w x - t w * u x ≤ t w * b x at hh
  rw [he] at hh
  have hh' := mul_le_mul_of_nonneg_right hw.1.le
    (mul_nonneg (by linarith : 0 ≤ c+1) (ha _ hx))
  linarith only [hh,hh']

end TangentChains.Pair
