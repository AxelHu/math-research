import SparseReturns.IrrationalMass
import ReturnEntropy

/-!
# Compatibility with the circle model of Preprint 224

The probability law on real representatives can use any lift.
The only arithmetic input to the Fourier estimates below is the
family of section bounds used in ReturnEntropy.
-/

open Real MeasureTheory

namespace SparseReturns
noncomputable section

def quotient (x : ℝ) : UnitAddCircle := (x : UnitAddCircle)
def circleLaw (μ : Measure ℝ) := μ.map quotient
def defect (μ : Measure ℝ) (k : ℕ) := 1 - ‖ReturnEntropy.coefficient (circleLaw μ) k‖

theorem quotient_measurable : Measurable quotient :=
  (AddCircle.continuous_mk' (1:ℝ)).measurable

theorem quotient_fract (x : ℝ) : quotient (Int.fract x) = quotient x := by
  have h : ((⌊x⌋:ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨⌊x⌋, by rw [zsmul_eq_mul, mul_one]⟩
  unfold quotient Int.fract
  rw [AddCircle.coe_sub, h, sub_zero]

theorem quotient_mul (p : ℕ) (x : ℝ) : quotient (p*x) = p • quotient x := by
  simpa only [nsmul_eq_mul] using
    (AddCircle.coe_nsmul (1:ℝ) (n:=p) (x:=x))

theorem invariant_circle {μ : Measure ℝ} {p : ℕ} (h : FibreEntropy.Invariant μ p) :
    ReturnEntropy.Invariant p (circleLaw μ) := by
  have hm : Measurable (fun x : UnitAddCircle => p • x) := (continuous_id.nsmul p).measurable
  refine ⟨hm,?_⟩
  have hf : Measurable (Int.fract : ℝ → ℝ) := measurable_id.fract
  have hp : Measurable (fun x : ℝ => Int.fract (p*x)) :=
    (measurable_const.mul measurable_id).fract
  have hh := congrArg (fun ν => ν.map quotient) h
  dsimp only at hh
  rw [Measure.map_map quotient_measurable hp, Measure.map_map quotient_measurable hf] at hh
  rw [circleLaw, Measure.map_map hm quotient_measurable]
  simpa only [Function.comp_def, quotient_fract, quotient_mul] using hh

instance circle_probability {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (circleLaw μ) :=
  Measure.isProbabilityMeasure_map quotient_measurable.aemeasurable

theorem grid_to_circle {μ : Measure ℝ} [IsProbabilityMeasure μ] (T : ℝ) (k : ℕ) :
    μ.real (gridNear T k)ᶜ ≤
      (circleLaw μ).real {x | exp (-(5*exp T)) ≤ ‖k • x‖} := by
  have hm : MeasurableSet {x : UnitAddCircle | exp (-(5*exp T)) ≤ ‖k • x‖} :=
    measurableSet_le measurable_const (continuous_id.nsmul k).norm.measurable
  rw [circleLaw,measureReal_def,measureReal_def,Measure.map_apply quotient_measurable hm]
  refine measureReal_mono (μ:=μ) ?_
  intro x hx
  change exp (-(5*exp T)) ≤ ‖k • quotient x‖
  rw [← quotient_mul,quotient, UnitAddCircle.norm_eq, ← neg_mul]
  by_contra! he
  exact hx ⟨round (k*x), he.le⟩

/-- The input from the section geometry of Preprint 224. -/
def SectionEstimates : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (γ : ℝ) (P : ReturnEntropy.Parameters σ γ),
    σ ≤ γ ∧ γ < 1 ∧ P.polygonEstimates 2 3

theorem circle_estimates {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : FibreEntropy.Invariant μ 2) (h₃ : FibreEntropy.Invariant μ 3)
    (hi : SectionEstimates) {σ : ℝ} (hs : 0 < σ) (hs' : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ T : ℝ, 0 ≤ T →
      μ.real (gridNear T k)ᶜ ≤ C * (5*exp T)^σ * defect μ k := by
  obtain ⟨γ,P,hsg,hg,hp⟩ := hi σ hs hs'
  have hv := ReturnEntropy.concentration_of_square (hs.trans_le hsg)
    (P.square_of_bands hs.le hsg hg hp)
  have hc := ReturnEntropy.frequency_lift (invariant_circle h₂) (invariant_circle h₃) hv
  refine ⟨P.constant/2,by linarith [P.constant_nonneg hg],?_⟩
  intro k T hT
  have hh := ReturnEntropy.coefficient_tail (p:=2) (by norm_num)
    (invariant_circle h₂) hc (P.constant_nonneg hg) k (5*exp T)
    (by linarith [Real.add_one_le_exp T])
  refine (grid_to_circle T k).trans ?_
  simpa only [show 2-1 = (1:ℕ) from rfl,one_mul,defect] using hh

end
end SparseReturns
