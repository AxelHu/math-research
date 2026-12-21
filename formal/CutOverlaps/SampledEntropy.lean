import CutOverlaps.SampledKernel

noncomputable section

/-! The same conditional law is simultaneously the
posterior required by the word-query interface, for
any translated mask read by the chosen data. -/

open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Dictionary.Kernel

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    (D : Cells Ω) (P : Measure Ω) [IsProbabilityMeasure P]

def push (q : Law Ω) (W : Ω → E) : Law E where
  size := q.size
  mass := q.mass
  prob := q.prob
  full := q.full
  value i := W (q.value i)

def draw (W : Ω → E) (x : Ω) := push (sample P (D.atPoint x)) W

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω] in
theorem atom (q : Law Ω) (W : Ω → E) (w : E) :
    (push q W).atom w = q.mean (({x | W x = w}).indicator fun _ => 1) := by
  change (∑ i, if W (q.value i) = w then q.weight i else 0) =
    ∑ i, q.weight i * ({x | W x = w}).indicator (fun _ => (1:ℝ)) (q.value i)
  exact Finset.sum_congr rfl fun i _ => by
    by_cases h : W (q.value i) = w <;> simp [h]

theorem posterior (W : Ω → E) {T : Ω → Finset ℤ} (known : reads D T) :
    Posterior P W T (draw D P W) := by
  refine ⟨space D,sub D,?_,?_⟩
  · intro A x y hy
    simp only [mem_setOf_eq,known x y hy]
  intro w
  simp only [draw,atom]
  exact conditional D P _

omit [MeasurableSingletonClass Ω] [Fintype Ω] in
theorem live : ∀ᵐ x ∂P, 0 < P.real (D.atPoint x) := Angles.live_ae P D

theorem support_ae :
    ∀ᵐ x ∂P, ∀ j, (sample P (D.atPoint x)).value j ∈ D.atPoint x := by
  filter_upwards [live D P] with x hx
  exact supported P _ hx

end CutOverlaps.Dictionary.Kernel

/-! Expected entropy of the sampled finite conditional
law is exactly the usual conditional entropy. This
holds after any further finite-valued observation. -/

open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Dictionary.Kernel

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    (D : Cells Ω) (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → E)

theorem mass (x : Ω) (hx : 0 < P.real (D.atPoint x)) (w : E) :
    (draw D P W x).atom w = P.real (D.atPoint x ∩ {y | W y = w}) / P.real (D.atPoint x) := by
  rw [draw,atom,mean P _ hx,integral_indicator (Set.toFinite _).measurableSet,setIntegral_const,
    smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply (Set.toFinite _).measurableSet,
    Set.inter_comm]
  rfl

theorem row (x : Ω) (hx : 0 < P.real (D.atPoint x)) (j : Fin (sample P (D.atPoint x)).size) :
    bits ((draw D P W x).fiber j) =
      Cells.score P univ (label W) D ((sample P (D.atPoint x)).value j) := by
  let y := (sample P (D.atPoint x)).value j
  have mem : y ∈ D.atPoint x := supported P _ hx j
  have eq : (draw D P W x).fiber j = Cells.chance P (label W) D y := by
    rw [Law.fiber_sum]
    change (draw D P W x).atom (W y) = _
    rw [mass D P W x hx,Cells.chance,Cells.fraction,D.stable mem]
    rfl
  have h : 0 < Cells.chance P (label W) D y := eq ▸ (draw D P W x).fiber_positive j
  have live : 0 < P.real (D.atPoint y) := by rwa [D.stable mem]
  have pos : 0 < P.real ((D.pair (label W)).atPoint y) :=
    (div_pos_iff_of_pos_right live).mp h
  rw [eq,Cells.score_chance P (label W) D pos]

theorem expected :
    (∫ x, (draw D P W x).information ∂P) = Cells.entropy P univ (label W) D := by
  rw [Cells.entropy,setIntegral_univ,←expectation D P (Cells.score P univ (label W) D)]
  apply integral_congr_ae
  filter_upwards [live D P] with x hx
  rw [Law.formula,Law.mean]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg ((draw D P W x).weight j * ·) (row D P W x hx j)

end CutOverlaps.Dictionary.Kernel
