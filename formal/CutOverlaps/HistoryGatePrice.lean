import CutOverlaps.HistoryGateSplit
import CutOverlaps.PacketGainStageProduct

/-! Recording the public selectors leaves exactly the information
of the three independent separated draws in each group. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Gate
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment} (r : Tail.Draw G)


open Dictionary (label)

theorem price_inj {X Y : Type} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : X → Y}
    (mp : MeasurePreserving f μ ν) (inj : Function.Injective f) :
    Dictionary.price ν id = Dictionary.price μ id := by
  have p := pull mp (label id)
  have eq : (label id).read mp.measurable = label id :=
    Cells.ext fun _ => Set.ext fun _ => inj.eq_iff
  rw [eq] at p
  exact p.symm

theorem price_copies {X : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ) :
    Dictionary.price (GroupGain.copies μ m) id = m * Dictionary.price μ id := by
  induction m with
  | zero =>
    have eq : label (id : (Fin 0 → X) → _) = blank _ := by
      apply Cells.ext
      intro x
      rw [blank_at]
      exact eq_univ_of_forall fun _ => Subsingleton.elim _ _
    simp [Dictionary.price,eq,Cells.entropy,Cells.score,pair_unit]
  | succ m ih =>
    have inj : Function.Injective
        (GroupGain.append : (Fin m → X) × (Fin 1 → X) → _) := by
      rintro ⟨a,b⟩ ⟨c,d⟩ eq
      change Fin.append a b = Fin.append c d at eq
      exact Prod.ext (funext fun i => (Fin.append_left a b i).symm.trans
        ((congrFun eq _).trans (Fin.append_left c d i)))
        (funext fun i => (Fin.append_right a b i).symm.trans
        ((congrFun eq _).trans (Fin.append_right c d i)))
    rw [price_inj (GroupGain.append_preserving μ m 1) inj,
      Stage.independent_price,ih,
      price_inj (GroupGain.one_preserving μ) (fun _ _ h => congrFun h 0)]
    push_cast
    ring

theorem price (M J : ℕ) [NeZero J] :
    entropy (law r M J) univ (label id) (label (idx r M J)) =
      3*M * Dictionary.price r.ν id := by
  have mp : MeasurePreserving (idx r M J) (law r M J) (indexLaw M J) :=
    ⟨measurable_fst,Measure.fst_prod⟩
  have eq : H (law r M J) (label (idx r M J)) = Dictionary.price (indexLaw M J) id :=
    pull mp (label id)
  have ref : (label id).refines (label (idx r M J)) := fun _ _ h => congrArg (idx r M J) h
  have e := difference (μ := law r M J) ref
  rw [eq] at e
  change Dictionary.price (law r M J) id = _ at e
  rw [Stage.independent_price (indexLaw M J) ((endsLaw r M).prod (middleLaw r M)),
    Stage.independent_price (endsLaw r M) (middleLaw r M),
    price_copies (r.ν.prod r.ν),price_copies r.ν,Stage.independent_price r.ν r.ν] at e
  linarith only [e]

end CutOverlaps.History.Gate
