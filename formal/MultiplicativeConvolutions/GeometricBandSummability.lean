import MultiplicativeConvolutions.BandLpInterpolation
/-! A power saving of the dyadic L¹ mass and dyadic exponential L∞ growth yield an actual summable L^(1+η) norm. -/
noncomputable section
namespace MultiplicativeConvolutions.GeometricBandSummability
open Filter MeasureTheory Topology Set
open MultiplicativeConvolutions.BandLpInterpolation
open scoped ENNReal
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {ν : Measure X}
theorem select_exponent {q v : ℝ} (hq : q<1) (hv : 0<v) : ∃ η : ℝ,0<η ∧ v^η*q<1 := by
  have h : ContinuousAt (fun η : ℝ=>v^η*q) 0 := (Real.continuousAt_const_rpow hv.ne').mul continuousAt_const
  have ht : ∀ᶠ η in 𝓝 (0:ℝ),v^η*q<1 := h.eventually_lt continuousAt_const (by simpa using hq)
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0,0<η:=self_mem_nhdsWithin
  exact (hpos.and (ht.filter_mono nhdsWithin_le_nhds)).exists

theorem finite_norm {f : X→E} (hf : Integrable f ν) {B η : ℝ} (hB : 0≤B) (hη : 0≤η)
    (hb : ∀ᵐ x ∂ν,‖f x‖≤B) : MemLp f (ENNReal.ofReal (1+η)) ν :=
  ⟨hf.1,(interpolate hf (integral_nonneg (fun x=>norm_nonneg (f x))) hB hη le_rfl hb).trans_lt ENNReal.ofReal_lt_top⟩

theorem summable_norms {f : ℕ→X→E} (hf : ∀ n,Integrable (f n) ν) {A B q v η : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hq : 0≤q) (hv : 0≤v) (hη : 0<η) (hsmall : v^η*q<1)
    (h₁ : ∀ᶠ n in atTop,(∫ x,‖f n x‖ ∂ν)≤A*q^n) (hb : ∀ n,∀ᵐ x ∂ν,‖f n x‖≤B*v^n) :
    Summable (fun n=>(eLpNorm (f n) (ENNReal.ofReal (1+η)) ν).toReal) := by
  obtain ⟨C,w,_,hw,hw1,h⟩:=geometric hf hA hB hq hv hη hsmall h₁ hb
  apply ((summable_geometric_of_lt_one hw hw1).mul_left C).of_norm_bounded_eventually_nat
  filter_upwards [h] with n hn
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hn)

theorem summable_masses {f : ℕ→X→E} {A q : ℝ} (hq : 0≤q) (hq' : q<1)
    (h₁ : ∀ᶠ n in atTop,(∫ x,‖f n x‖ ∂ν)≤A*q^n) :
    Summable (fun n=>∫ x,‖f n x‖ ∂ν) := by
  apply ((summable_geometric_of_lt_one hq hq').mul_left A).of_norm_bounded_eventually_nat
  exact h₁.mono (fun n hn=>by simpa only [Real.norm_of_nonneg (integral_nonneg (fun x=>norm_nonneg (f n x)))] using hn)
end MultiplicativeConvolutions.GeometricBandSummability
