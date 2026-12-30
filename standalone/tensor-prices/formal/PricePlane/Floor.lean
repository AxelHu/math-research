module

public import PricePlane.Converse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The cost floor in the shared-gate model

For independent choices of the two transmission dimensions, the
logarithmic price is at least min(lam,2(a+b)) times log d. In
particular the dimension coefficient lam cannot be decreased on long
segments for simultaneous arbitrary unitaries in this model.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Channel

open Fintype LinearMap Real
variable {R S T J : Type*} [Fintype R] [Fintype S] [Fintype T] [Fintype J] [AddGroup J]
    {M : J → J → Map S T} {α : ℂ}

omit [Fintype J] in
theorem Implements.dimensions (g : Implements R M α) (ha : α ≠ 0) :
    card R ≤ card S ∧ card R ≤ card T := by
  obtain ⟨E,D,_,_,h⟩ := g 0 (fun _ => true)
  have h₀ (x : Box R) : D (M 0 0 (E x)) = α • x := by simpa using h 0 x
  have hi : Function.Injective E := by
    intro x y he
    apply (smul_right_inj ha).mp
    rw [← h₀,← h₀,he]
  have hs : Function.Surjective D := by
    intro y
    exact ⟨M 0 0 (E (α⁻¹ • y)),(h₀ _).trans (smul_inv_smul₀ ha _)⟩
  simpa only [Box,finrank_euclideanSpace] using
    And.intro (finrank_le_finrank_of_injective hi) (finrank_le_finrank_of_surjective hs)

theorem amplitude [Nonempty R] (h : Passive M) (g : Implements R M α) : ‖α‖ ≤ 1 := by
  obtain ⟨E,D,he,hd,h₀⟩ := g 0 (fun _ => true)
  let x := EuclideanSpace.basisFun R ℂ (Classical.arbitrary R)
  have hx : ‖x‖ = 1 := OrthonormalBasis.norm_eq_one _ _
  have h₁ : ‖M (0+0) 0 (E x)‖^2 ≤ ‖E x‖^2 :=
    (Finset.single_le_sum (f := fun i => ‖M i 0 (E x)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (0+0))).trans (h.column 0 _)
  have h₂ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₁
  have h₃ := (hd _).trans (h₂.trans (he x))
  rw [h₀,ite_eq_left rfl,norm_smul,hx,mul_one] at h₃
  exact h₃

private theorem weighted {a b lam s t k d u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ lam)
    (hs : k ≤ s) (ht : k ≤ t) (hu : u ≤ 0)
    (h₁ : k+2*(d+u) ≤ s) (h₂ : k+2*(d+u) ≤ t) :
    min lam (2*(a+b))*d ≤ a*s+b*t-(a+b)*k-lam*u := by
  have h₃ : min lam (2*(a+b))*(d+u) ≤ a*(s-k)+b*(t-k) := by
    rcases le_total (d+u) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans
        (add_nonneg (mul_nonneg ha (sub_nonneg.mpr hs)) (mul_nonneg hb (sub_nonneg.mpr ht)))
    · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) h).trans
      linarith [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb]
  linarith [mul_le_mul_of_nonpos_right (min_le_left lam (2*(a+b))) hu]

theorem cost_floor [Nonempty R] (h : Passive M) (g : Implements R M α) (hα : α ≠ 0)
    {a b lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ lam) :
    min lam (2*(a+b))*log (card J) ≤
      a*log (card S) + b*log (card T) - (a+b)*log (card R) - lam*log ‖α‖ := by
  obtain ⟨hs,ht⟩ := g.dimensions hα
  have hr : (0 : ℝ) < card R := by exact_mod_cast card_pos (α := R)
  have hj : (0 : ℝ) < card J := by exact_mod_cast card_pos (α := J)
  have hn := norm_pos_iff.mpr hα
  have he := converse h g
  have hf (w : ℝ) (hw : card R * ((card J : ℝ)*‖α‖)^2 ≤ w) :
      log (card R)+2*(log (card J)+log ‖α‖) ≤ log w := by
    have hh := log_le_log (by positivity) hw
    rw [log_mul hr.ne' (by positivity),log_pow,log_mul hj.ne' hn.ne'] at hh
    norm_num at hh
    exact hh
  exact weighted ha hb hl (log_le_log hr (by exact_mod_cast hs))
    (log_le_log hr (by exact_mod_cast ht)) (log_nonpos hn.le (amplitude h g))
    (hf _ (he.trans (min_le_left _ _))) (hf _ (he.trans (min_le_right _ _)))

end PhasePrices.Plane.Channel
