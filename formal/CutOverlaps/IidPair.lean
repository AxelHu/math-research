import CutOverlaps.IidUnique

/-! Split the first letter from the future code. No independence
of two entire shifted copies of a path is used. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Line.Iid
open Components TestGeometry

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν] {n : ℕ}

variable [Nonempty A] {f : A → ℝ → ℝ} (sys : Interval f)
    (μ : Measure segment) [IsProbabilityMeasure μ]

include sys in
theorem inside (w : Path A) : point f w ∈ segment :=
  isClosed_Icc.mem_of_tendsto (converge sys ⟨0,origin⟩ w)
    (Eventually.of_forall fun n => compose_invariant sys.forward n w origin)

def code (w : Path A) : segment := ⟨point f w,inside sys w⟩

theorem measurable_code (meas : Measurable (point f)) : Measurable (code sys) :=
  meas.subtype_mk

theorem law_code (fixed : Invariant ν sys μ) (meas : Measurable (point f)) :
    (independent ν).map (code sys) = μ := by
  apply (MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0:ℝ)) (b := 1))).map_injective
  rw [Measure.map_map measurable_subtype_coe (measurable_code sys meas)]
  exact (identify ν sys μ fixed meas).symm

theorem next (x y : Path A) :
    code sys (shift 1 (splice 1 (x,y))) = code sys (shift 1 y) := by
  apply Subtype.ext
  change point f (shift 1 (splice 1 (x,y))) = point f (shift 1 y)
  unfold point
  refine congrArg (limUnder atTop) (funext fun n => ?_)
  refine congrFun (maps_agree f n ?_) _
  funext i
  simp [block,shift,splice]

theorem pair (meas : Measurable (point f)) :
    (independent ν).map (fun w => (w 0, code sys (shift 1 w))) =
      ν.prod ((independent ν).map (code sys)) := by
  let head := fun w : Path A => w 0
  let tail := code sys ∘ shift 1
  have mh : Measurable head := measurable_pi_apply _
  have mt : Measurable tail := (measurable_code sys meas).comp (measurable_shift 1)
  have mb : Measurable (fun w : Path A => (w 0, code sys (shift 1 w))) := mh.prodMk mt
  have e : (fun w : Path A => (w 0,code sys (shift 1 w))) ∘ splice 1 =
      Prod.map head tail := by
    funext z
    exact Prod.ext (by simp [head,splice]) (next sys z.1 z.2)
  have a : (independent ν).map head = ν := Measure.infinitePi_map_eval (fun _ : ℤ => ν) 0
  have b : (independent ν).map tail = (independent ν).map (code sys) := by
    rw [← Measure.map_map (measurable_code sys meas) (measurable_shift 1),independent_shift]
  calc
    _ = (joint (independent ν) 1).map (fun w => (w 0, code sys (shift 1 w))) := by
      rw [independent_splice]
    _ = _ := by
      rw [joint,Measure.map_map mb (measurable_splice _),e,
        ← Measure.map_prod_map _ _ mh mt,a,b]

end CutOverlaps.Line.Iid
