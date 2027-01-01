import RPSpace

/-! # A single measured set at an arbitrary real height -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead.RightPhase


variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}

/-- Rewriting the reading exactly at all heights, including atoms. -/
lemma level_reading (P : Profile ν G) (t : ℝ) (f : X → ℝ) :
    reading ν G high t f = exp t * ∫ y in {y | exp t < G y}, f y ∂ν := by
  let E := {y | exp t < G y}
  have he : MeasurableSet E := measurableSet_lt measurable_const P.meas
  have hh : (fun y ↦ f y * high t (G y)) = E.indicator (fun y ↦ exp t * f y) := by
    ext y
    by_cases hy : exp t < G y <;> simp [E,high,Set.indicator,hy,mul_comm]
  rw [reading,hh,integral_indicator he,integral_const_mul]

lemma block_lower {C H : ℝ → ℝ} {A : ℝ} (e : Envelope C A) (s : Secants C H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ≥ 0, δ ≤ H t := by
  let u := 2*A+1
  have hu : 0 < u := by unfold u; linarith [e.1]
  have hp : 0 < exp u - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hu)
  refine ⟨1/(exp u-1),by positivity,?_⟩
  intro t ht
  rw [div_le_iff₀ hp,mul_comm]
  have ha := abs_le.mp (e.2 t)
  have hb := abs_le.mp (e.2 (t+u))
  rw [max_eq_right ht] at ha
  rw [max_eq_right (add_nonneg ht hu.le)] at hb
  exact le_trans (by unfold u at *; linarith only [ha.2,hb.1]) (s.upper t u hu.le)

lemma scale_error {t h x y a W δ : ℝ} {n : ℤ}
    (hh : 0 < h) (hx : t ≤ 2*h*n)
    (hy : 0 < δ) (he : δ ≤ y) (hw : 0 ≤ W)
    (hb : (n:ℝ) * |x-a*y| ≤ W) :
    t*|x/y-a| ≤ 2*h*W/δ := by
  have hp := hy.trans_le he
  rw [show x/y-a=(x-a*y)/y by field_simp,abs_div,abs_of_pos hp,← mul_div_assoc]
  have hz : 0 ≤ 2*h*W := by positivity
  refine le_trans ?_ (div_le_div_of_nonneg_left hz hy he)
  apply div_le_div_of_nonneg_right _ hp.le
  have hi := mul_le_mul_of_nonneg_right hx (abs_nonneg (x-a*y))
  have hj := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*h by positivity)
  linarith only [hi,hj]

variable [MetricSpace X] {η : Measure X} {h : ℝ}

/-- A single strict level, normalized by its own volume, for all real heights.
A test can be any bounded measurable 1-Lipschitz function. -/
def OneLevel (ν η : Measure X) (G : X → ℝ) (h : ℝ) :=
  ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ t ≥ h,
    let E := {y | exp t < G y}
    0 < ν.real E ∧ δ ≤ exp t * ν.real E ∧ ∀ f, Test f →
      t * |(∫ y in E, f y ∂ν) / ν.real E - (∫ y, f y ∂η)| ≤ K

variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ}
    {e : L → X ≃ᵐ X} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η]

theorem one_level (g : Geometry η G p e z R) (D : Cascade ν G p m h e)
    (M : Data p m h (total ν G trim) (total ν G high) (total ν G keep)) :
    OneLevel ν η G h := by
  have hh := D.span
  obtain ⟨A,ha⟩ := has_envelope hh M.cap
    (positive_total D.profile (D.profile.bound_cap L))
  obtain ⟨δ,hδ,hpos⟩ := block_lower ha M.bounds
  obtain ⟨W,hw,hW⟩ := uniform_centered g D M
  refine ⟨δ,2*h*W/δ,hδ,by positivity,?_⟩
  intro t ht E
  have he := hpos t (hh.le.trans ht)
  have hmass : δ ≤ exp t * ν.real E := by rwa [D.profile.strict_mass] at he
  have hv : 0 < ν.real E := pos_of_mul_pos_right (hδ.trans_le hmass) (exp_pos _).le
  refine ⟨hv,hmass,?_⟩
  intro f hf
  let n : ℤ := ⌊t/h⌋
  let x := t-n*h
  have hn : (1:ℤ) ≤ n := Int.le_floor.mpr ((le_div_iff₀ hh).mpr (by simpa using ht))
  have hy : (n:ℝ)*h ≤ t := (le_div_iff₀ hh).mp (Int.floor_le (t/h))
  have hz : t < ((n:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (t/h))
  have hx : x ∈ Icc 0 h := by
    unfold x
    constructor <;> linarith only [hy,hz]
  have hU := hW x hx n (by omega) f hf
  rw [show x+n*h=t from sub_add_cancel _ _] at hU
  have hu : t ≤ 2*h*n := by
    have hm : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hz,mul_le_mul_of_nonneg_right hm hh.le]
  have hE := scale_error hh hu hδ he hw hU
  rw [level_reading D.profile,D.profile.strict_mass,mul_div_mul_left _ _ (exp_pos t).ne'] at hE
  exact hE

end LatticeRead.RightPhase
end
