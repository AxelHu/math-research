import RPCost
import RPSteps

/-! # Centring the two truncations with uniform height control -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead.RightPhase

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R)
variable (D : Cascade ν G p m h e) (K : Supported L ν G F)

omit [MetricSpace X] in
lemma positive_total (P : Profile ν G) (K : Supported L ν G F) (t : ℝ) :
    0 ≤ total ν G F t :=
  integral_nonneg (fun y ↦ K.nonnegative _ _ (P.pos y))

include g D K in
theorem spatial_time (c : Controlled p m h (total ν G F)) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ x ∈ Icc 0 h, ∀ n : ℤ, 0 < n → ∀ f, Test f →
      (n:ℝ) * errors p m h ν η e G F x n f ≤ U := by
  have hh := D.span
  have hr := g.positive
  obtain ⟨A,ha⟩ := has_envelope hh c (positive_total D.profile K)
  have hn := ha.1
  obtain ⟨B,hb,hB⟩ := local_cost D.walk hh c ha h hr
  have hp := reach_nn m h
  let U := 2*R*(A+h)+4*R*reach m h
  have hu : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ 2*R*h := by positivity
  obtain ⟨W,hw,hW⟩ := step_rate m (Test (X := X)) hu hv hb
  refine ⟨W,hw,?_⟩
  intro x hx
  apply hW
  · intro n hn f hf
    have h0 : 0 ≤ x+(n:ℝ)*h :=
      add_nonneg hx.1 (mul_nonneg (by exact_mod_cast hn.le) hh.le)
    have ht := (abs_le.mp (ha.2 (x+n*h))).2
    rw [max_eq_right h0] at ht
    have ht' : total ν G F (x+n*h) ≤ A+h+n*h := by linarith only [ht,hx.2]
    rw [errors,deviation]
    refine (abs_sub _ _).trans ((add_le_add (initial_bound g hf D K _)
      (response_bound g hf D.walk _)).trans ?_)
    unfold U
    linarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ 2*R by positivity)]
  · intro n hn ε hε
    exact advance g D K (le_of_mul_le_mul_left
      ((hB x (by rw [abs_of_nonneg hx.1]; exact hx.2) n hn.le).trans hε)
      (by exact_mod_cast hn : (0:ℝ) < n))

lemma side_identity (D : Cascade ν G p m h e) (η : Measure X)
    (t : ℝ) (f : X → ℝ) (hf : Test f) :
    reading ν G high t f - base η f * total ν G high t =
      deviation p m h ν η e G trim t f - deviation p m h ν η e G keep t f := by
  have P := D.profile
  have hc := P.bound_cap L
  have hb := P.bound_low L
  rw [decomposition P _ hf,deviation,deviation,effect,effect,
    raw hf (hc.finite _),raw hf (hb.finite _)]
  change reading ν G trim t f - reading ν G keep t f - base η f * total ν G high t =
    reading ν G trim t f - base η f * total ν G trim t - response p m h η e f -
    (reading ν G keep t f - base η f * total ν G keep t - response p m h η e f)
  rw [P.sum]
  ring

include g D in
theorem uniform_centered
    (M : Data p m h (total ν G trim) (total ν G high) (total ν G keep)) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ x ∈ Icc 0 h, ∀ n : ℤ, 0 < n → ∀ f, Test f →
      (n:ℝ) * |reading ν G high (x+n*h) f -
                            base η f * total ν G high (x+n*h)| ≤ W := by
  obtain ⟨U,hu,hU⟩ := spatial_time g D (D.profile.bound_cap L) M.cap
  obtain ⟨V,hv,hV⟩ := spatial_time g D (D.profile.bound_low L) M.small
  refine ⟨U+V,add_nonneg hu hv,?_⟩
  intro x hx n hn f hf
  rw [side_identity D η _ f hf]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _)
    (show (0:ℝ) ≤ n by exact_mod_cast hn.le)).trans ?_
  rw [mul_add]
  exact add_le_add (hU x hx n hn f hf) (hV x hx n hn f hf)

end LatticeRead.RightPhase
end
