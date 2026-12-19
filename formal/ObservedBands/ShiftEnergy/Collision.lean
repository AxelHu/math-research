import ObservedBands.ShiftEnergy.Cell
import PeakFlat.ActualMoment

/-! Weighted collision formula for an arbitrary finite measure.
It keeps the two source variables in their original space. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible PeakFlat.LowPassSchwartz
open scoped ComplexConjugate
variable {V : Type*} [MeasurableSpace V] {ν : Measure V} {f : V → ℂ}

def paired (f : V → ℂ) (z : V × V) := f z.1 * conj (f z.2)

theorem Good.paired (hf : Good ν f) : Good (ν.prod ν) (paired f) := by
  refine ⟨hf.measurable.comp_fst.mul
    (Complex.continuous_conj.comp_aestronglyMeasurable hf.measurable.comp_snd),?_⟩
  have ha : ∀ᵐ z ∂ν.prod ν, ‖f z.1‖≤1 :=
    Measure.quasiMeasurePreserving_fst.ae hf.bounded
  have hb : ∀ᵐ z ∂ν.prod ν, ‖f z.2‖≤1 :=
    Measure.quasiMeasurePreserving_snd.ae hf.bounded
  filter_upwards [ha,hb] with z hx hy
  rw [ShiftEnergy.paired,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ hx (norm_nonneg _) hy

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [MeasurableSpace V] in
theorem phase_flip (ξ x : V) : phase ξ x=phase x ξ := by
  simp only [phase,real_inner_comm x ξ]

omit [MeasurableSpace V] in
theorem phase_pair (ξ x y : V) : phase (x-y) ξ=phase ξ x*conj (phase ξ y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg,phase_flip x,phase_flip y]

theorem collision (ν : Measure V) [IsFiniteMeasure ν] (f : V → ℂ) (ξ : V) :
    (↑(‖transform ν f ξ‖^2):ℂ)=
      ∫ z, paired f z*phase (z.1-z.2) ξ ∂ν.prod ν := by
  let g := fun x => f x*phase ξ x
  have hc : (∫ x, conj (g x) ∂ν)=conj (∫ x, g x ∂ν) :=
    Complex.conjLIE.toLinearIsometry.integral_comp_comm (μ:=ν) g
  calc
    _ = (∫ x, g x ∂ν)*(∫ x, conj (g x) ∂ν) := by
      rw [hc,Complex.mul_conj,Complex.sq_norm]
      rfl
    _ = _ := by
      refine (integral_prod_mul (μ:=ν) (ν:=ν) g (fun x => conj (g x))).symm.trans ?_
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        simp only [g,paired,phase_pair,map_mul]
        ring

end ShiftEnergy
