import Escape.Thin

/-! # A harmonic detector of atypical directional loss -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Escape
open MeasureTheory FlagRecovery.Barrier RowWalk
open FlagRecovery.Barrier.Irreducible

section Shadow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)]
    {μ : Measure (Sphere V)} [IsProbabilityMeasure μ]

def shadow (B : Action V) (x : V) (t : ℝ) :=
  {y : Sphere V | |inner ℝ y.val (B x)| ≤ t * ‖adj B y.val‖}

lemma shadow_meas (B : Action V) (x : V) (t : ℝ) : MeasurableSet (shadow B x t) := by
  have h : Continuous (fun y : Sphere V ↦ adj B y.val) :=
    (adj B).toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
  exact (isClosed_le (continuous_subtype_val.inner continuous_const).abs
    (continuous_const.mul h.norm)).measurableSet

omit [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)] in
lemma dual_chain (B D : Action V) (y : V) :
    adj (B.trans D) y = adj B (adj D y) := by
  change LinearMap.adjoint (D.toLinearMap.comp B.toLinearMap) y =
    LinearMap.adjoint B.toLinearMap (LinearMap.adjoint D.toLinearMap y)
  rw [LinearMap.adjoint_comp,LinearMap.comp_apply]

omit [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)] in
lemma shadow_pull (B D : Action V) (x : V) (t : ℝ) :
    next (adj D) ⁻¹' shadow B x t = shadow (B.trans D) x t := by
  ext y
  change |inner ℝ (normalize (adj D y.val)) (B x)| ≤ t*‖adj B (normalize (adj D y.val))‖ ↔
    |inner ℝ y.val (D (B x))| ≤ t * ‖adj (B.trans D) y.val‖
  have hp := RowWalk.norm_pos (adj D) y.property
  unfold RowWalk.normalize
  rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hp),adj_pair,map_smul,
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,dual_chain,mul_left_comm t]
  exact mul_le_mul_iff_right₀ (inv_pos.mpr hp)

omit [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)] in
lemma shadow_initial (x : V) (t : ℝ) :
    shadow (LinearEquiv.refl ℝ V) x t = tube x t := by
  ext y
  have h : adj (LinearEquiv.refl ℝ V) y.val = y.val := by
    change LinearMap.adjoint (LinearMap.id : Module.End ℝ V) y.val = _
    rw [LinearMap.adjoint_id]
    rfl
  change |inner ℝ y.val x| ≤ t*‖adj (LinearEquiv.refl ℝ V) y.val‖ ↔ |inner ℝ x y.val| ≤ t
  rw [h,y.property,mul_one,real_inner_comm]

variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
variable {T : L → Action V}

def shield (μ : Measure (Sphere V)) (x : V) (t : ℝ) (B : Action V) : ℝ :=
  2 * μ.real (shadow B x t)

omit [MeasurableSingletonClass L] [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
theorem shield_harmonic (h : Steady p T μ) (x : V) (t : ℝ) (B : Action V) :
    ∑ i, p.real {i} * shield μ x t (B.trans (T i)) = shield μ x t B := by
  unfold shield
  conv_rhs => rw [h _ (shadow_meas _ _ _),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shadow_pull,mul_left_comm]

end Shadow

section Detection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)]
    {μ : Measure (Sphere V)} [IsProbabilityMeasure μ]
    {t : ℝ}

omit [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)] in
lemma witness (B : Action V) (x : Sphere V) :
    ∃ z : Sphere V, op B.toLinearMap ≤ 2 * ‖B z.val‖ := by
  by_contra! h
  have h₀ := (RowWalk.norm_pos B x.property).trans_le (unit_le_op B x.property)
  have h₁ : op B.toLinearMap ≤ op B.toLinearMap / 2 :=
    extend_norm _ (by positivity) (fun y hy ↦ by
      change ‖B y‖ ≤ _
      linarith [h ⟨y,hy⟩])
  linarith

omit [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)] in
lemma detection (B : Action V) (x z : Sphere V) (ht : 0 < t)
    (h : (2/t)*‖B x.val‖ ≤ t * op B.toLinearMap)
    (hz : op B.toLinearMap ≤ 2 * ‖B z.val‖) :
    (tube (next B z).val t)ᶜ ⊆ shadow B x.val t := by
  intro y hy
  have hh : t < |inner ℝ (next B z).val y.val| := not_le.mp hy
  have h₁ := mul_le_mul_of_nonneg_left hh.le (norm_nonneg (B z.val))
  have h₂ : ‖B z.val‖ * |inner ℝ (next B z).val y.val| ≤ ‖adj B y.val‖ := by
    rw [← abs_of_nonneg (norm_nonneg (B z.val)),← abs_mul,← real_inner_smul_left]
    change |inner ℝ (‖B z.val‖ • RowWalk.normalize (B z.val)) y.val| ≤ _
    rw [recover_norm,real_inner_comm,← adj_pair]
    simpa only [z.property,mul_one] using abs_real_inner_le_norm (adj B y.val) z.val
  have h₃ := mul_le_mul_of_nonneg_left hz ht.le
  have h₄ : 2*‖B x.val‖ ≤ t * op B.toLinearMap * t := by
    rw [div_mul_eq_mul_div] at h
    exact (div_le_iff₀ ht).mp h
  change |inner ℝ y.val (B x.val)| ≤ t * ‖adj B y.val‖
  apply (abs_real_inner_le_norm _ _).trans
  rw [y.property,one_mul]
  have h₅ : t * op B.toLinearMap ≤ 2 * ‖adj B y.val‖ := by linarith
  linarith [mul_le_mul_of_nonneg_right h₅ ht.le]

theorem shield_large (B : Action V) (x : Sphere V) (ht : 0 < t)
    (hs : ∀ y : Sphere V, μ.real (tube y.val t) < 1/2)
    (h : (2/t)*‖B x.val‖ ≤ t * op B.toLinearMap) :
    1 ≤ shield μ x.val t B := by
  obtain ⟨z,hz⟩ := witness B x
  have hh := measureReal_mono (μ := μ) (detection B x z ht h hz)
  rw [measureReal_compl (tube_meas _ _),probReal_univ] at hh
  unfold shield
  linarith [hs (next B z)]

end Detection

end Escape
end
