import CutOverlaps.IntervalIntrinsic
import CutOverlaps.DifferenceRealTargets

/-!
A formulation on the original unit interval. The output point is the
limit of the prefix applied to zero. The entropy cells use equality
of the maps on the interval, including its endpoints. Neither quantity
is defined by a choice of analytic extension.
-/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open Components

abbrev segment : Set ℝ := Icc 0 1

theorem origin : (0 : ℝ) ∈ segment := left_mem_Icc.mpr zero_le_one

theorem endpoint : (1 : ℝ) ∈ segment := right_mem_Icc.mpr zero_le_one

variable {A : Type*} {f : A → ℝ → ℝ}

structure Interval (f : A → ℝ → ℝ) : Prop where
  forward : ∀ a, MapsTo (f a) segment segment
  analytic : ∀ a, AnalyticOnNhd ℝ (f a) segment
  slope : ∀ a, ∀ x ∈ segment, 0 < |deriv (f a) x| ∧ |deriv (f a) x| < 1

def point (f : A → ℝ → ℝ) (w : Path A) : ℝ :=
  limUnder atTop (fun n => composeMaps f n w 0)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

def exponent (f : A → ℝ → ℝ) (p : Process A) : ℝ :=
  ∫ x, bits |deriv (f (x 0)) (point f (shift 1 x))| ∂p.law

def Conclusion (f : A → ℝ → ℝ) (p : Process A) : Prop :=
  (∀ w, Tendsto (fun n => composeMaps f n w 0) atTop (𝓝 (point f w))) ∧
  Measurable (point f) ∧ 0 < exponent f p ∧
  ∃ R : ℝ, Tendsto (fun n : ℕ => entropyOf p (originalLabel f segment n) / n)
    atTop (𝓝 R) ∧
    Ball.Hausdorff (p.law.map (point f)) (min 1 (R / exponent f p))

/-- This names the target of the general real theorem. -/
def Target (f : A → ℝ → ℝ) : Prop :=
  Interval f → (¬ ∃ x ∈ segment, ∀ a, f a x = x) →
    ∀ p : Process A, p.Positive → Conclusion f p

variable (r : Realized f segment Unit)

omit [MeasurableSingletonClass A] in
theorem prefix_limit (x : ℝ) (hx : x ∈ segment) (w : Path A) :
    Tendsto (fun n => composeMaps f n w x) atTop (𝓝 (r.observation.point w : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [r.system.shrinking.uniform pos] with n close
  have near := close w ⟨x,r.contains hx⟩ (r.observation.point (shift n w))
  rw [r.observation.word,Subtype.dist_eq,r.system.value] at near
  exact near

omit [MeasurableSingletonClass A] in
theorem point_eq : point f = Subtype.val ∘ r.observation.point :=
  funext fun w => (prefix_limit r 0 origin w).limUnder_eq

theorem from_interval (p : Process A) (h : r.IntervalFormula p) : Conclusion f p := by
  have e : exponent f p = r.observation.lyapunov p := by
    unfold exponent Phase.Presentation.lyapunov Phase.Presentation.speed
    simp only [point_eq r, Function.comp_apply, Real.norm_eq_abs]
  unfold Conclusion
  rw [e,point_eq r]
  exact ⟨prefix_limit r 0 origin,measurable_subtype_coe.comp r.observation.on_core,
    h.1,rateOf r.system.inner p,h.2.2.2.1,h.2.2.2.2.2.2.2.2.2⟩

end CutOverlaps.Line
