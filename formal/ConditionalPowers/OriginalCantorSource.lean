import ConditionalPowers.OriginalCantorPrefixes
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalCantorSource
open OriginalCantorCoding OriginalCantorPrefixes
def p:Measure (Fin 2):=(PMF.uniformOfFintype (Fin 2)).toMeasure
instance : IsProbabilityMeasure p:=by dsimp [p];infer_instance
def bern:Measure Addr:=Measure.infinitePi (fun _:ℕ=>p)
instance : IsProbabilityMeasure bern:=by dsimp [bern];infer_instance
def source (r:ℝ):Measure ℝ:=bern.map (code r)
def words (x:Addr) (n:ℕ):Set Addr:={y | Same n x y}
theorem cylinder (x:Addr) (n:ℕ):bern (words x n)=(2:ℝ≥0∞)⁻¹^n:=by
  have eq:words x n=Set.pi (Finset.range n) (fun j=>{x j}):=by
    ext v;change (∀ j<n,x j=v j) ↔ ∀ j∈(Finset.range n:Set ℕ),v j∈{x j}
    simp [eq_comm]
  rw [eq,bern,Measure.infinitePi_pi _ (fun _ _=>measurableSet_singleton _)]
  simp [p,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply]
theorem cylinderReal (x:Addr) (n:ℕ):bern.real (words x n)=((2:ℝ)⁻¹)^n:=by simp [Measure.real,cylinder]
theorem probability {r:ℝ} (hr:0≤r) (h:r<1):IsProbabilityMeasure (source r):=
  Measure.isProbabilityMeasure_map (OriginalCantorCoding.continuous hr h).measurable.aemeasurable
theorem carried {r:ℝ} (hr:0≤r) (h:r<1):∀ᵐ y ∂source r,y∈range (code r):=by
  have cont:=OriginalCantorCoding.continuous hr h
  exact ae_map_iff (by exact cont.measurable.aemeasurable) (isCompact_range cont).measurableSet |>.mpr (ae_of_all _ fun x=>mem_range_self x)
theorem scales {r:ℝ} (hr:0<r) (h:r<1/2) (x:Addr) (n:ℕ) {b:ℝ}:
    (r^n<b → (2:ℝ)⁻¹^n ≤ (source r).real (ball (code r x) b)) ∧
    (b≤(1-2*r)*r^n → (source r).real (ball (code r x) b) ≤ (2:ℝ)⁻¹^n):=by
  have one:r<1:=by linarith
  have eq:(source r).real (ball (code r x) b)=bern.real (code r ⁻¹' ball (code r x) b):=by
    rw [Measure.real,source,Measure.map_apply (OriginalCantorCoding.continuous hr.le one).measurable measurableSet_ball];rfl
  rw [eq,←cylinderReal x n]
  constructor
  · intro lt;refine measureReal_mono ?_ (measure_ne_top _ _)
    intro y hy;apply mem_ball.mpr
    rw [dist_comm (code r y) (code r x)];exact (diameter hr h n x y hy).trans_lt lt
  · intro le;refine measureReal_mono ?_ (measure_ne_top _ _)
    intro y hy
    by_contra neg
    have lo:=separated hr h n x y neg
    have up:=mem_ball.mp hy
    exact (not_lt_of_ge (le.trans lo)) (by simpa [dist_comm] using up)
#print axioms cylinder
#print axioms scales
end ConditionalPowers.OriginalCantorSource
