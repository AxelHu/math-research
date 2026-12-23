import CutOverlaps.HistoryProfileGood

/-! Transfer to weighted copies and to a fixed pair of exterior words. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Profile
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ]

variable {i j : ℕ} {U : X → Piece G} {V : Y → Piece G}

theorem preserved (f : X ≃ Y) (weight : ∀ x, μ.real {x} = ν.real {f x}) :
    MeasurePreserving f μ ν := by
  have hf : Measurable f := measurable_of_finite _
  refine ⟨hf,Measure.ext_of_singleton fun y => ?_⟩
  have pre : f ⁻¹' {y} = {f.symm y} := Set.ext fun _ => f.apply_eq_iff_eq_symm_apply
  rw [Measure.map_apply hf (measurableSet_singleton _),pre]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simpa only [measureReal_def,Equiv.apply_symm_apply] using weight (f.symm y)

namespace Good

theorem reindex (h : Good D J δ n c i ν V) (f : X ≃ Y)
    (weight : ∀ x, μ.real {x} = ν.real {f x}) (agree : ∀ x, U x = V (f x)) :
    Good D J δ n c i μ U where
  low x := by rw [agree]; exact h.low _
  high x := by rw [agree]; exact h.high _
  bound := by
    intro Z _ _ _ τ _ z P
    have mp := (preserved f weight).prod (MeasurePreserving.id τ)
    have eq : watch P U z = watch P V z ∘ Prod.map f id := by
      funext x
      simp only [watch,Function.comp_apply,run,Prod.map,agree,id]
    rw [eq,mapped mp]
    exact h.bound _ _ _

omit [Fintype X] [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem weaken (h : Good D J δ n c i μ U) (pos : 0 ≤ δ)
    (width : c ≤ e) (bill : i ≤ j) : Good D J δ n e j μ U where
  low := h.low
  high x := (h.high x).trans (add_le_add le_rfl (Nat.cast_le.mpr width))
  bound τ _ z P := (h.bound τ z P).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr bill) (by positivity))

omit [Fintype X] [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem aux (ok : ∀ x, Tail.charge D (U x) ≤ c) : Good D J δ 0 c 0 μ U where
  low x := by simpa using cost_nn (U x)
  high x := by simpa using ok x
  bound := by intros; simp [band]

theorem surround (h : Good D J δ n c i μ U) (pos : 0 ≤ δ)
    (P Q : Piece G) (left : Tail.charge D P ≤ m) (right : Tail.charge D Q ≤ l) :
    Good D J δ n (m+c+l) (m+i) μ (fun x => P.join ((U x).join Q)) where
  low x := by
    linarith only [h.low x,cost_nn P,cost_nn Q,
      Piece.cost_lower P ((U x).join Q),Piece.cost_lower (U x) Q]
  high x := by
    simp only [Nat.cast_add]
    linarith only [left,right,h.high x,charge_join D P ((U x).join Q),charge_join D (U x) Q]
  bound := by
    intro Z _ _ _ τ _ z S
    have lo : ((0:ℕ):ℝ) ≤ P.cost := by simpa using cost_nn P
    have hi : Tail.charge D P ≤ ((0:ℕ):ℝ) + m := by simpa using left
    obtain ⟨start,finish⟩ := cost_shift D S P lo hi
    simp only [Nat.add_zero] at start finish
    rw [Nat.cast_add,add_mul]
    refine (band_shift _ pos start finish).trans (add_le_add le_rfl ?_)
    exact h.bound τ (Q.act ∘ z) (S.join P)

end Good
end CutOverlaps.History.Profile
