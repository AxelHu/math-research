import CutOverlaps.HistoryTailBatchMap

/-! Pull the separated middle component outside the other four
independent records by reindexing exactly the prescribed product law. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {C L N : ℕ} {θ β : ℝ} {q : Source K}

variable {A B X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure B} [IsProbabilityMeasure μ]
    {U : A → Piece G} {V : B → Piece G}

variable {Y Z : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {γ : Measure X} [IsProbabilityMeasure γ] {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {τ : Measure Z} [IsProbabilityMeasure τ]

def shuffle (A B X Y Z : Type) :
    ((A × B × X) × Y) × Z ≃ (((A × B) × Y) × Z) × X where
  toFun u := ((((u.1.1.1,u.1.1.2.1),u.1.2),u.2),u.1.1.2.2)
  invFun v := (((v.1.1.1.1,v.1.1.1.2,v.2),v.1.1.2),v.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

local notation "OriginalLaw" => Measure.prod (Measure.prod (Measure.prod ν (Measure.prod μ γ)) ρ) τ
local notation "Outside" => Measure.prod (Measure.prod (Measure.prod ν μ) ρ) τ

omit [Fintype A] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] in
theorem shuffle_weight (x : ((A × B × X) × Y) × Z) :
    (OriginalLaw).real {x} = ((Outside).prod γ).real {shuffle A B X Y Z x} := by
  obtain ⟨⟨⟨a,b,s⟩,y⟩,z⟩ := x
  simp only [shuffle,Equiv.coe_fn_mk,prod_weight]
  ring

omit [MeasurableSingletonClass X] [IsProbabilityMeasure γ] in
theorem Batch.middle [Nonempty A] [Nonempty B] [Nonempty Y] [Nonempty Z]
    {M : X → Piece G} (h : Batch D n k a c γ M)
    (P Q : A → B → Y → Z → Piece G)
    (W : ((A × B × X) × Y) × Z → Piece G)
    (shape : ∀ i j x y z, W (((i,j,x),y),z) =
      (P i j y z).join ((M x).join (Q i j y z)))
    (first : ∀ i j y z, charge D (P i j y z) ≤ b)
    (last : ∀ i j y z, charge D (Q i j y z) ≤ e) :
    Batch D n k a (toll D+(b+c+e)) (OriginalLaw) W := by
  let F := fun v : (((A × B) × Y) × Z) × X =>
    (P v.1.1.1.1 v.1.1.1.2 v.1.1.2 v.1.2).join
      ((M v.2).join (Q v.1.1.1.1 v.1.1.1.2 v.1.1.2 v.1.2))
  have ok : Batch D n k a (toll D+(b+c+e)) ((Outside).prod γ) F := by
    apply Batch.mix
    rintro ⟨⟨⟨i,j⟩,y⟩,z⟩
    exact h.surround _ _ (first i j y z) (last i j y z)
  refine ok.reindex (shuffle A B X Y Z) shuffle_weight ?_
  rintro ⟨⟨⟨i,j,x⟩,y⟩,z⟩
  exact shape i j x y z

end CutOverlaps.History.Tail
