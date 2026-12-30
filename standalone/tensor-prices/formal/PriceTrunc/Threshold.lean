module

public import PriceTrunc.Projection

/-!
# A left truncation without a choice of singular vectors

Charge R² for each discarded dimension and keep the Hilbert–Schmidt
energy of the retained output. If some vector still violates the desired
operator norm bound, discarding its output costs at most one dimension
and removes more than R² of energy. A maximal affordable discarded
subspace therefore gives the required orthogonal projection.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Truncation

open Module

variable {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def Affordable (B : Register ι →L[ℂ] E) (R : ℝ) (W : Submodule ℂ E) : Prop :=
  (finrank ℂ W : ℝ) * R^2 + hsSq (Wᗮ.starProjection.comp B) ≤ hsSq B

theorem affordable_bot (B : Register ι →L[ℂ] E) (R : ℝ) : Affordable B R ⊥ := by
  simp [Affordable,Submodule.starProjection_top]

theorem discarded_zero {W : Submodule ℂ E} {v : E} (hv : v ∈ W) :
    Wᗮ.starProjection v = 0 :=
  Wᗮ.starProjection_apply_eq_zero_iff.mpr (by rwa [W.orthogonal_orthogonal])

theorem affordable_extend {B : Register ι →L[ℂ] E} {R : ℝ} {W : Submodule ℂ E}
    (hW : Affordable B R W) (hR : 0 < R) (v : Register ι)
    (hv : R * ‖v‖ < ‖Wᗮ.starProjection (B v)‖) :
    ∃ U : Submodule ℂ E, W < U ∧ Affordable B R U := by
  have hn : B v ∉ W := by
    intro hm
    rw [discarded_zero hm,norm_zero] at hv
    exact (mul_nonneg hR.le (norm_nonneg v)).not_gt hv
  have hy : B v ≠ 0 := fun he => hn (he ▸ W.zero_mem)
  let U := W ⊔ Submodule.span ℂ {B v}
  have hu : B v ∈ U := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hw : W ≤ U := le_sup_left
  refine ⟨U,lt_of_le_not_ge hw (fun h => hn (h hu)),?_⟩
  have hdim : (finrank ℂ U : ℝ) ≤ (finrank ℂ W : ℝ) + 1 := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℂ {B v})
    rw [finrank_span_singleton hy] at he
    have hd : finrank ℂ U ≤ finrank ℂ W + 1 := (Nat.le_add_right _ _).trans_eq he
    exact_mod_cast hd
  let D := Wᗮ.starProjection.comp B - Uᗮ.starProjection.comp B
  have hd : D v = Wᗮ.starProjection (B v) := by
    change Wᗮ.starProjection (B v) - Uᗮ.starProjection (B v) = _
    rw [discarded_zero hu,sub_zero]
  have henergy : R^2 ≤ hsSq D := by
    rw [← hd] at hv
    have he := (sq_lt_sq₀ (mul_nonneg hR.le (norm_nonneg v)) (norm_nonneg (D v))).mpr hv
    rw [mul_pow] at he
    by_contra! hbad
    exact (he.trans_le (norm_apply_sq_le D v)).not_ge
      (mul_le_mul_of_nonneg_right hbad.le (sq_nonneg _))
  have hsplit : hsSq D + hsSq (Uᗮ.starProjection.comp B) =
      hsSq (Wᗮ.starProjection.comp B) := hsSq_nested B (Submodule.orthogonal_le hw)
  unfold Affordable at hW ⊢
  linarith only [hW,henergy,hsplit,mul_le_mul_of_nonneg_right hdim (sq_nonneg R)]

theorem maximal_discard (B : Register ι →L[ℂ] E) {R : ℝ} (hR : 0 < R) :
    ∃ W : Submodule ℂ E, Affordable B R W ∧ ‖Wᗮ.starProjection.comp B‖ ≤ R := by
  let A := {W : Submodule ℂ E | Affordable B R W}
  obtain ⟨W,hW,hmax⟩ := wellFounded_gt.has_min A ⟨⊥,affordable_bot B R⟩
  refine ⟨W,hW,ContinuousLinearMap.opNorm_le_bound _ hR.le fun v => ?_⟩
  by_contra! hv
  obtain ⟨U,hlt,hU⟩ := affordable_extend hW hR v hv
  exact hmax U hU hlt

/-- The kept space K gives the left projector. Its orthogonal complement
is precisely the range of the complementary projector. -/
theorem truncate (B : Register ι →L[ℂ] E) {R : ℝ} (hR : 0 < R) :
    ∃ K : Submodule ℂ E, ‖K.starProjection.comp B‖ ≤ R ∧
      (finrank ℂ Kᗮ : ℝ) ≤ hsSq B / R^2 := by
  obtain ⟨W,hW,hn⟩ := maximal_discard B hR
  refine ⟨Wᗮ,hn,?_⟩
  rw [W.orthogonal_orthogonal,le_div_iff₀ (sq_pos_of_pos hR)]
  exact (le_add_of_nonneg_right (hsSq_nonneg _)).trans hW

end PhasePrices.Truncation
