import CutOverlaps.DiscSampling
import CutOverlaps.TrimProbability

/-! Freeze a proposed W and pull its continuation back through
the original experiment. All tested events read nonnegative
coordinates only. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Grid Avoid

variable {A : Type*} [MeasurableSpace A] [Nonempty A] {b m : ℕ}

def place (u : Word A b) (x : Path A) := attach b (extend u,future x)

theorem measurable_place (u : Word A b) : Measurable (place u) :=
  (measurable_attach b).comp (measurable_const.prodMk measurable_future)

omit [MeasurableSpace A] in
theorem place_event (u : Word A b) {E : Set (Path A)} :
    later 0 (place u ⁻¹' E) := by
  intro x y eq
  have same : future x = future y := by
    funext i
    exact eq i (by omega)
  simp only [mem_preimage,place,same]

omit [MeasurableSpace A] in
theorem read_place (u : Word A b) (x : Path A) (m : ℕ) :
    block b m (place u x) = block 0 m x := by
  funext i
  have e : ¬ (b:ℤ) + i.val < b := by omega
  simp [block,place,attach,e,future]

omit [MeasurableSpace A] in
theorem place_fixed (u : Word A b) {E : Set (Path A)} (h : later 0 E) :
    attach b ⁻¹' (E ∩ wordEvent u) =
      wordEvent u ×ˢ ((fun y => attach b (extend u,y)) ⁻¹' E) := by
  ext ⟨x,y⟩
  change (attach b (x,y) ∈ E ∧ block 0 b (attach b (x,y)) = u) ↔
    block 0 b x = u ∧ attach b (extend u,y) ∈ E
  rw [before_attach,and_comm]
  apply and_congr_right
  intro eq
  refine h _ _ (fun i hi => ?_)
  by_cases early : i < (b:ℤ)
  · have same : block 0 b x = block 0 b (extend u) := by rw [read_extend,eq]
    have value := congrFun same ⟨i.toNat,by omega⟩
    simp only [block,Nat.cast_zero,zero_add,Int.toNat_of_nonneg (show 0 ≤ i by omega)] at value
    simp only [attach,early,if_true,value]
  simp only [attach,early,if_false]

variable [MeasurableSingletonClass A]

theorem freeze_word (p : Process A) (ν : Measure (Path A)) [IsProbabilityMeasure ν]
    (u : Word A b) {E : Set (Path A)} (h : later 0 E) (me : MeasurableSet E) :
    (experiment p b (ν.map future)).real (E ∩ wordEvent u) =
      wordProb p u * ν.real (place u ⁻¹' E) := by
  letI : IsProbabilityMeasure (ν.map future) :=
    Measure.isProbabilityMeasure_map measurable_future.aemeasurable
  have laterE : later 0 (E ∩ wordEvent u) :=
    fun x y eq => and_congr (h x y eq) (word_later u x y eq)
  have meas := me.inter (word_measurable u)
  have m : MeasurableSet ((fun y => attach b (extend u,y)) ⁻¹' E) :=
    (measurable_const.prodMk measurable_id) (measurable_attach b me)
  rw [measureReal_def,laterE.mass meas,right,Measure.map_apply (measurable_attach _) meas,
    place_fixed u h,Measure.prod_prod,Measure.map_apply measurable_future m,ENNReal.toReal_mul]
  rfl

end CutOverlaps.Angles
