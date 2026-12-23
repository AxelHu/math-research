import CutOverlaps.PlaceSelectPulseErgodic
import CutOverlaps.HistoryGuardLinear
import CutOverlaps.HistoryVarInvariant

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers
variable {B : Type*} [NeZero n] {V : Submodule ℝ ℂ} {q : Frame A}
namespace Pulse
variable (W : B → Word A n)
open DistinctPressure
omit [NeZero n] in
theorem charges (real : q.real) (w : Word A n) :
    ∑ i, CutOverlaps.bits |q.factor (w i)| = -Pressure.bits ‖Guard.lin q (List.ofFn w)‖ := by
  induction n with
  | zero => simp [Guard.lin_nil]
  | succ n ih =>
    rw [Fin.sum_univ_succ,ih (fun i => w i.succ),List.ofFn_succ,Guard.lin_cons,norm_mul,
      Pressure.bits_mul (show 0 < ‖q.a (w 0)‖ from q.positive _) (Guard.norm_pos _ _),q.norm_factor real]
    change -Real.log ‖q.a (w 0)‖ / Real.log 2 + _ = _
    rw [neg_div,neg_add]
    rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
    (ν : Measure B) [IsProbabilityMeasure ν]

theorem charge (real : q.real) (low : ∀ b, period l ≤ ‖Guard.lin q (List.ofFn (W b))‖) :
    (n:ℝ)*(law W ν).chi q.factor ≤ l := by
  let mid := (Cylinder.coin n).prod (Line.independent ν)
  let read := fun z : Fin n × Path B => (z.1,z.2 0)
  let g := fun z : Fin n × B => CutOverlaps.bits |q.factor (W z.2 z.1)|
  let f := fun w : Path A => CutOverlaps.bits |q.factor (w 0)|
  have h : MeasurePreserving read mid ((Cylinder.coin n).prod ν) :=
    (MeasurePreserving.id _).prod
      (show MeasurePreserving (fun x : Path B => x 0) (Line.independent ν) ν from
        ⟨measurable_pi_apply _,Measure.infinitePi_map_eval (fun _ : ℤ => ν) 0⟩)
  have e : ∀ z, f (lay W z) = g (read z) := by
    intro z
    have ee : (lay W z) 0 = W (z.2 0) z.1 := by
      change spell W z.2 (0+z.1.val) = _
      rw [zero_add,spelling]
    unfold f
    rw [ee]
  have mf : Measurable f := (measurable_of_finite (fun i => CutOverlaps.bits
    |q.factor i|)).comp (measurable_pi_apply 0)
  change (n:ℝ)*(∫ w, f w ∂mid.map (lay W)) ≤ _
  rw [integral_map (meas_lay W).aemeasurable mf.aestronglyMeasurable]
  simp_rw [e]
  rw [Dictionary.Kernel.transfer h g,integral_prod_symm _ Integrable.of_finite,
    mul_comm,←integral_mul_const]
  have m : ∀ b, (∫ i, g (i,b) ∂Cylinder.coin n) * (n:ℝ) ≤ l := by
    intro b
    have mass : ∀ i : Fin n, (Cylinder.coin n).real {i} = (n:ℝ)⁻¹ := by
      intro i
      rw [measureReal_def,Cylinder.coin,ProbabilityTheory.uniformOn_univ]
      simp
    rw [integral_fintype Integrable.of_finite]
    simp_rw [mass,smul_eq_mul,←Finset.mul_sum]
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    rw [mul_comm,←mul_assoc,mul_inv_cancel₀ hn,one_mul]
    change ∑ i, CutOverlaps.bits |q.factor (W b i)| ≤ _
    rw [charges real]
    have r := Pressure.bits_le (period_pos l) (low b)
    rw [period,tolerance,Pressure.bits_two_rpow] at r
    linarith
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (μ := ν) Integrable.of_finite (integrable_const _) m

end Pulse
end Variation

end CutOverlaps.History.Sets
