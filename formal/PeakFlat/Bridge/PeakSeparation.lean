import PeakFlat.Bridge.PeakCorrelation
import PeakFlat.Bridge.PairStop

/-! Two large near-maximal frequencies cannot have nontrivial separation
which is small compared with their length. No arithmetic is assumed. -/

noncomputable section
namespace PeakBridge.PeakSystem
open Filter Topology Finset

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (T : PeakSystem I V)

theorem local_exclusion :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ x y, R ≤ ‖x‖ → 1 ≤ ‖x-y‖ → ‖x-y‖ ≤ 1/T.a →
      T.θ-δ ≤ ‖T.F x‖ → ‖T.F y‖ < T.θ-δ := by
  obtain ⟨q,hq,hgap⟩ := T.gap
  let ε := T.θ*(1-q)/4
  have hε : 0 < ε := div_pos (mul_pos T.θ_pos (sub_pos.mpr hq)) (by norm_num)
  obtain ⟨R,δ,hδ,H⟩ := T.bounded_correlation (1/T.a) hε
  obtain ⟨S,hS⟩ := T.tail ε hε
  refine ⟨max R S,min δ ε,lt_min hδ hε,fun x y hx h₁ h₂ hX => ?_⟩
  obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp hx
  rw [norm_sub_rev] at h₁ h₂
  have hc := H _ hx₁ ((sub_le_sub_left (min_le_left _ _) _).trans hX) (y-x) h₂
  rw [correlation,add_sub_cancel] at hc
  have hm := norm_le_norm_sub_add (T.F y) (T.F x*T.F (y-x))
  rw [norm_mul] at hm
  have hu : ‖T.F x‖*‖T.F (y-x)‖ ≤ T.θ*q+ε := by
    refine (mul_le_mul_of_nonneg_right (hS x hx₂) (norm_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hgap _ h₁) T.θ_pos.le)
      (mul_le_of_le_one_right hε.le (T.bounded _))
  have he : 4*ε=T.θ*(1-q) := by unfold ε; ring
  linarith only [hc,hm,hu,he,hε,min_le_right δ ε]

theorem relative_exclusion :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ x y, 1 ≤ ‖x-y‖ → B*‖x-y‖ ≤ ‖x‖ →
      T.pairValue x y < T.θ+T.θ-η := by
  obtain ⟨R,δ,hδ,H⟩ := T.local_exclusion
  obtain ⟨S,hS⟩ := T.tail (δ/3) (by positivity)
  let A := max R (max S 0)
  have hA : 0 ≤ A := (le_max_right S 0).trans (le_max_right _ _)
  have hR : R ≤ A := le_max_left _ _
  have hs : S ≤ A := (le_max_left S 0).trans (le_max_right _ _)
  refine ⟨A+1,δ/3,by positivity,by positivity,fun x y hd hr => ?_⟩
  obtain ⟨u,v,h₁,h₂,h₃,h₄⟩ := T.pair_stop x y hd hr
  have hu := le_trans (le_mul_of_one_le_right (by positivity : 0 ≤ A+1) h₁) h₃
  have hv : A ≤ ‖v‖ := by
    have he := norm_le_norm_sub_add u v
    have hb := le_mul_of_one_le_right hA h₁
    linarith only [he,hb,h₃]
  have hU := hS u (by linarith only [hu,hs])
  have hV := hS v (hs.trans hv)
  refine h₄.trans_lt ?_
  unfold pairValue
  rcases lt_or_ge ‖T.F u‖ (T.θ-δ) with hlt|hge
  · linarith only [hlt,hV,hδ]
  have hlt := H u v (by linarith only [hR,hu]) h₁ h₂ hge
  linarith only [hlt,hU,hδ]

end PeakBridge.PeakSystem
