import LatticeRead.Contraction

/-! # Uniform cap expansion over all real heights -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section Comparison

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}

lemma compare_tests (P : Profile ν G) (hf : UnitTest f) {x y : ℝ} (hxy : x ≤ y) :
    |reading ν G trim y f - reading ν G trim x f| ≤
      total ν G trim y - total ν G trim x := by
  rw [reading,reading,← integral_sub (hf.1.multiply (P.finite _)) (hf.1.multiply (P.finite _)),
    total,total,← integral_sub (P.finite _) (P.finite _),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((P.finite _).sub (P.finite _))
  apply Eventually.of_forall
  intro z
  have hn : 0 ≤ trim y (G z) - trim x (G z) :=
    sub_nonneg.mpr (min_le_min le_rfl (exp_le_exp.mpr hxy))
  rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg hn]
  exact mul_le_of_le_one_left hn (hf.2 _)

lemma elevate {P : ℤ → ℝ → Prop} {S : Set ℝ} (hs : IsCompact S)
    (ha : ∀ x, ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ U, P n y) :
    ∀ᶠ n in atTop, ∀ y ∈ S, P n y := by
  choose U hu hn using ha
  obtain ⟨s,_,hcover⟩ := hs.elim_nhds_subcover U (fun x _ ↦ hu x)
  filter_upwards [(Finset.eventually_all s).mpr (fun i _ ↦ hn i)] with n he
  intro y hy
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hcover hy)
  obtain ⟨hi,h⟩ := Set.mem_iUnion.mp hx
  exact he x hi y h

end Comparison

section Together

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R) (T : Test f)
variable (D : Cascade ν G p m h e) (K : Supported L ν G F)

lemma sandwich {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ a b, x ∈ Ioo a b ∧ u b - u a ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x := x)) _ (half_pos he)
  refine ⟨x-δ/2,x+δ/2,⟨by linarith,by linarith⟩,?_⟩
  have h₁ := hd (x := x+δ/2) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  have h₂ := hd (x := x-δ/2) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  linarith only [h₁,h₂]

include g D in
theorem equally (M : Data p m h (total ν G trim) (total ν G high) (total ν G keep))
    (S : Set ℝ) (hs : IsCompact S) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℤ in atTop, ∀ x ∈ S, ∀ f, UnitTest f →
      |reading ν G trim (x+n*h) f - (n*h + limitAt h (total ν G trim) x) * base η f -
         response p m h η e f| ≤ ε := by
  let C := total ν G trim
  let Q := limitAt h C
  have hm := M.cap.monotone D.walk
  have hv : Continuous Q :=
    (M.inherited.lipschitz (fun y ↦ (M.limits y).2)).continuous
  have hδ : 0 < ε/6 := by positivity
  apply elevate hs
  intro x
  obtain ⟨a,b,hx,hd⟩ := sandwich hv x hδ
  refine ⟨Ioo a b,Ioo_mem_nhds hx.1 hx.2,?_⟩
  have hn (y : ℝ) : ∀ᶠ n : ℤ in atTop, |C (y+n*h)-n*h-Q y| ≤ ε/6 := by
    filter_upwards [(M.cap.limit D.walk y).eventually (Metric.ball_mem_nhds _ hδ)] with n h₁
    rw [Real.dist_eq] at h₁
    exact h₁.le
  filter_upwards [hn a,hn b,expansion g D (D.profile.bound_cap L) M.cap a _ hδ]
    with n ha hb hl
  intro y hy f hf
  have h₁ : |reading ν G trim (y+n*h) f - reading ν G trim (a+n*h) f| ≤ ε/2 := by
    have ht : C (y+n*h) ≤ C (b+n*h) := M.cap.mono (add_le_add_left hy.2.le _)
    refine (compare_tests D.profile hf (add_le_add_left hy.1.le _)).trans ?_
    change C _ - C _ ≤ _
    linarith only [ht,abs_le.mp ha,abs_le.mp hb,hd]
  have h₂ : |(Q y-Q a)*base η f| ≤ ε/6 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hm hy.1.le))]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr (hm hy.1.le))
      (unit_base η hf)).trans ((sub_le_sub (hm hy.2.le) le_rfl).trans hd)
  have h₃ := hl f hf
  change |reading ν G trim (a+n*h) f - (n*h + Q a) * base η f -
    response p m h η e f| ≤ _ at h₃
  change |reading ν G trim (y+n*h) f - (n*h + Q y) * base η f -
    response p m h η e f| ≤ _
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,he]

end Together

section Height

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R) (T : Test f)
variable (D : Cascade ν G p m h e) (K : Supported L ν G F)

def ConstantTerm (ν η : Measure X) (G : X → ℝ) (c : ℝ → ℝ) (J : (X → ℝ) → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ f, UnitTest f →
    |reading ν G trim t f - (t + c t) * base η f - J f| ≤ ε

include g D in
theorem real_time (M : Data p m h (total ν G trim) (total ν G high) (total ν G keep)) :
    ConstantTerm ν η G (fun x ↦ limitAt h (total ν G trim) x-x) (response p m h η e) := by
  intro ε he
  let Q := limitAt h (total ν G trim)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (equally g D M (Icc 0 h) isCompact_Icc ε he)
  have hh := D.span
  filter_upwards [eventually_ge_atTop ((N:ℝ)*h)] with t ht
  intro f hf
  let n : ℤ := ⌊t/h⌋
  let x := t-n*h
  have hn : N ≤ n := Int.le_floor.mpr ((le_div_iff₀ hh).mpr ht)
  have hx : x ∈ Icc 0 h := by
    have ha := (le_div_iff₀ hh).mp (Int.floor_le (t/h))
    have hb := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (t/h))
    change 0 ≤ t - (⌊t/h⌋ : ℤ)*h ∧ t - (⌊t/h⌋ : ℤ)*h ≤ h
    constructor <;> linarith only [ha,hb]
  have heq : x+n*h = t := sub_add_cancel _ _
  have hp : Q (x+n*h) - (x+n*h) = Q x - x := M.outcome.correction.int_mul n x
  rw [heq] at hp
  have hu := hN n hn x hx f hf
  rw [heq] at hu
  change |reading ν G trim t f - (t + (Q t-t)) * base η f - response p m h η e f| ≤ _
  rw [show t+(Q t-t) = n*h+Q x by linarith only [hp,heq]]
  exact hu

end Height

end LatticeRead
end
