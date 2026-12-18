import ConditionalPowers.ClockAverageFubini
import ConditionalPowers.ClockTimeAverages
import Mathlib.Tactic

/-! The bounded actual expectation is measurable over the whole time
axis after a harmless extension by time zero. Translation of its
real-time average loses only the two end intervals. -/
noncomputable section
namespace ConditionalPowers.ClockObserverTime
open MeasureTheory Measure Set Topology Filter
open ClockAverageFubini ClockTimeAverages ClockEquicontinuity
open ClockStateLaw ClockReachable ClockPositiveSupport JointClockSemigroup
open scoped ENNReal Nat

variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
variable [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
variable [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)] [MeasurableMul₂ (Joint G)]

theorem observer_time_measurable
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i)
    (a : ∀ i,A i) (f : Joint G→ℝ) (hf : Measurable f)
    (x : stateSpace d U a) :
    Measurable (fun t : ℝ=>∫ y,f y ∂actualLaw p d hd U a (max t 0) (x:Joint G)) := by
  classical
  let t' (n : ℕ) (t : ℝ) : Icc (0:ℝ) (n:ℝ) := ⟨min (max t 0) (n:ℝ),
    ⟨le_min (le_max_right _ _) (Nat.cast_nonneg n),min_le_right _ _⟩⟩
  let F (n : ℕ) (t : ℝ) := ∫ y,f y ∂actualLaw p d hd U a (t' n t : ℝ) (x:Joint G)
  have hM (n : ℕ) : Measurable (F n) := by
    have hT : Measurable (t' n) := ((measurable_id.max measurable_const).min measurable_const).subtype_mk
    exact (windowExpectation_measurable p d hd U a n f hf).comp (measurable_const.prodMk hT)
  have hCover (t : ℝ) : ∃ n : ℕ,t≤(n:ℝ) := ⟨⌈t⌉₊,Nat.le_ceil t⟩
  have hF := Measurable.find (f:=F) (p:=fun n t=>t≤(n:ℝ)) hM
    (fun n=>measurableSet_Iic) hCover
  have e (t : ℝ) : (t' (Nat.find (hCover t)) t : ℝ)=max t 0 :=
    min_eq_left (max_le (Nat.find_spec (hCover t)) (Nat.cast_nonneg _))
  simpa only [F,e] using hF

theorem actual_time_shift_rate
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i)
    (a : ∀ i,A i) (f : Joint G→ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ v,‖f v‖≤C)
    (x : stateSpace d U a) {s T : ℝ} (hs : 0≤s) (hT : 0<T) :
    ‖((∫ t in Icc 0 T,∫ y,f y ∂actualLaw p d hd U a (t+s) (x:Joint G))/T)-
       clockMean p d hd U a f T (x:Joint G)‖≤2*C*s/T := by
  let g (t : ℝ) := ∫ y,f y ∂actualLaw p d hd U a (max t 0) (x:Joint G)
  have hG : Measurable g := observer_time_measurable p d hd U a f hf x
  have hB (t : ℝ) : ‖g t‖≤C := by
    have H := norm_integral_le_of_norm_le_const
      (μ:=actualLaw p d hd U a (max t 0) (x:Joint G)) (f:=f) (C:=C) (ae_of_all _ hC)
    simpa only [probReal_univ,mul_one] using H
  have hI (u v : ℝ) : IntervalIntegrable g volume u v := by
    letI : IsFiniteMeasure (volume.restrict (uIoc u v)) := ⟨by
      change (volume.restrict (Ioc (min u v) (max u v))) Set.univ < ∞
      rw [Measure.restrict_apply_univ,Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    rw [intervalIntegrable_iff]
    exact (integrable_const C).mono' hG.aestronglyMeasurable (ae_of_all _ hB)
  have E₁ : (∫ t in Icc 0 T,∫ y,f y ∂actualLaw p d hd U a (t+s) (x:Joint G)) =
      ∫ t in s..T+s,g t := by
    calc
      _ = ∫ t in Icc 0 T,g (t+s) := setIntegral_congr_fun measurableSet_Icc (fun t ht=>by
        dsimp only [g]
        rw [max_eq_left (add_nonneg ht.1 hs)])
      _ = ∫ t in (0:ℝ)..T,g (t+s) := by rw [intervalIntegral.integral_of_le hT.le,integral_Icc_eq_integral_Ioc]
      _ = _ := by rw [intervalIntegral.integral_comp_add_right,zero_add]
  have E₂ : (∫ t in Icc 0 T,∫ y,f y ∂actualLaw p d hd U a t (x:Joint G)) =
      ∫ t in (0:ℝ)..T,g t := by
    rw [intervalIntegral.integral_of_le hT.le,← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht=>by dsimp only [g]; rw [max_eq_left ht.1])
  rw [clockMean,E₁,E₂,←sub_div]
  exact shifted_average_residual_le g hI hB hs hT

#print axioms observer_time_measurable
#print axioms actual_time_shift_rate
end ConditionalPowers.ClockObserverTime
