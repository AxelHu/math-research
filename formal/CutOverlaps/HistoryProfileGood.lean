import CutOverlaps.HistoryProfileBand

/-! Short-window entropy for a finite sequence with arbitrary
deterministic prefix and independent finite tail. -/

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

def run (U : X → Piece G) (z : Y → unitInterval) (w : X × Y) :=
  (U w.1).act (z w.2)

def watch (P : Piece G) (U : X → Piece G) (z : Y → unitInterval) :=
  P.act ∘ run U z

structure Good (D : Distortion.Data G.map Line.segment) (J : ℕ) (δ : ℝ)
    (n c i : ℕ) {X : Type} [MeasurableSpace X] (μ : Measure X) (U : X → Piece G) : Prop where
  low : ∀ x, (n:ℝ) ≤ (U x).cost
  high : ∀ x, Tail.charge D (U x) ≤ n+c
  bound : ∀ {Z : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (τ : Measure Z) [IsProbabilityMeasure τ] (z : Z → unitInterval) (P : Piece G),
      band (observed (μ.prod τ) (watch P U z)) J δ ⌈P.cost⌉₊ n ≤ i*(δ*J)

namespace Good

theorem concat (pos : 0 ≤ δ) (h : Good D J δ n c i μ U) (g : Good D J δ m e j ν V) :
    Good D J δ (n+m) (c+e) (i+c+j) (μ.prod ν) (fun x => (U x.1).join (V x.2)) where
  low x := by
    rw [Nat.cast_add]
    exact (add_le_add (h.low _) (g.low _)).trans (Piece.cost_lower _ _)
  high x := by
    simp only [Nat.cast_add]
    linarith only [charge_join D (U x.1) (V x.2),h.high x.1,g.high x.2]
  bound := by
    intro Z _ _ _ τ _ z P
    have eq : observed ((μ.prod ν).prod τ)
        (watch P (fun x : X × Y => (U x.1).join (V x.2)) z) =
        observed (μ.prod (ν.prod τ)) (watch P U (run V z)) :=
      mapped (measurePreserving_prodAssoc μ ν τ) (watch P U (run V z))
    rw [eq,band_add,Nat.cast_add,Nat.cast_add,add_mul (_ + _),add_mul (i:ℝ),
      add_assoc (_ * _)]
    refine add_le_add (h.bound _ _ _) ?_
    refine mix_sum (watch P U (run V z)) _ (fun x => ?_)
    obtain ⟨start,finish⟩ := cost_shift D P (U x) (h.low x) (h.high x)
    exact (band_shift (observed (ν.prod τ) (watch (P.join (U x)) V z))
      pos start finish).trans (add_le_add le_rfl (g.bound _ _ _))

theorem mix {W : X × Y → Piece G}
    (g : ∀ x, Good D J δ n c i ν (fun y => W (x,y))) :
    Good D J δ n c i (μ.prod ν) W where
  low w := (g w.1).low w.2
  high w := (g w.1).high w.2
  bound := by
    intro Z _ _ _ τ _ z P
    let f := fun x : X × Y × Z => watch P W z ((x.1,x.2.1),x.2.2)
    have eq : observed ((μ.prod ν).prod τ) (watch P W z) =
        observed (μ.prod (ν.prod τ)) f := mapped (measurePreserving_prodAssoc μ ν τ) f
    rw [eq]
    exact mix_sum f _ (fun x => (g x).bound τ z P)

end Good
end CutOverlaps.History.Profile
