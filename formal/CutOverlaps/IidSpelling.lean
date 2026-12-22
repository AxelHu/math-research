import CutOverlaps.LineBernoulli
import CutOverlaps.StepChild
import CutOverlaps.PairProduct

/-! The law of a spelling, before passing to distinct products.
The last-letter decomposition uses the splice identity at that
fixed position. It also handles the empty word. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Line.Iid
open Components TestGeometry

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν] {n : ℕ}

def weight (w : Word A n) : ℝ := ∏ i, ν.real {w i}

omit [MeasurableSingletonClass A] [Fintype A] [IsProbabilityMeasure ν] in
theorem weight_snoc (w : Word A n) (a : A) :
    weight ν (Fin.snoc w a : Word A (n+1)) = weight ν w * ν.real {a} := by
  unfold weight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]

omit [Fintype A] in
theorem first (a : A) : (independent ν).real (cylinder 0 (fun _ : Fin 1 => a)) =
    ν.real {a} := by
  have law : (independent ν).map (fun x => x 0) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℤ => ν) 0
  have ev : cylinder 0 (fun _ : Fin 1 => a) = (fun x : Path A => x 0) ⁻¹' {a} := by
    ext w
    change (block 0 1 w = fun _ => a) ↔ w 0 = a
    constructor
    · intro h
      simpa [block] using congrFun h 0
    intro h
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    simpa [block] using h
  rw [ev,measureReal_def,← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton a),law]
  rfl

theorem probability (w : Word A n) :
    (independent ν).real (cylinder 0 w) = weight ν w := by
  induction n with
  | zero =>
    have e : cylinder 0 w = univ := Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
    simp [weight,e]
  | succ n ih =>
    obtain ⟨⟨a,u⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (n+1) => A)).surjective w
    change (independent ν).real (cylinder 0 (Fin.snoc u a : Word A (n+1))) =
      weight ν (Fin.snoc u a : Word A (n+1))
    have h := (bernoulli ν).independent_tail (fun v : Word A n => v = u)
      (fun _ : Fin 1 => a)
    change (joint (independent ν) n).real (cylinder 0 u ∩ cylinder n (fun _ : Fin 1 => a)) =
      (independent ν).real (cylinder 0 u) * (independent ν).real (cylinder 0 (fun _ : Fin 1 => a)) at h
    rw [independent_splice,Step.followed,Fin.append_right_eq_snoc,ih,first] at h
    rw [weight_snoc]
    exact h

theorem average (n : ℕ) (g : Word A n → ℝ) :
    (∫ w, g (block 0 n w) ∂independent ν) = ∑ v, weight ν v * g v := by
  have m : Measurable g := measurable_of_finite _
  rw [← integral_map (measurable_block 0 n).aemeasurable m.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [smul_eq_mul,measureReal_def,Measure.map_apply (measurable_block _ _) (measurableSet_singleton v)]
  exact congrArg (· * g v) (probability ν v)

end CutOverlaps.Line.Iid
