import CutOverlaps.HistoryOrientMap

/-! The exceptional scale counts add, with the fixed overrun
of the first piece paid only once. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

variable {d} {U : X → List A} {U' : Y → List A}

namespace Good

set_option maxHeartbeats 650000 in
theorem concat (pos : 0 ≤ δ) (h : Good d J δ n c j μ U) (g : Good d J δ m e l ν U') :
    Good d J δ (n+m) (c+e) (j+c+l) (μ.prod ν) (fun x => U x.1 ++ U' x.2) where
  low x := by
    rw [Nat.cast_add]
    exact (add_le_add (h.low _) (g.low _)).trans (Split.cost_lower d _ _)
  high x := by
    simp only [Nat.cast_add]
    linarith only [Split.fee_join d (U x.1) (U' x.2),h.high x.1,g.high x.2]
  bound := by
    intro Z _ _ _ τ _ z hz P
    let f := watch φ P U (run φ U' z)
    have eq : level ((μ.prod ν).prod τ)
        (watch φ P (fun x : X × Y => U x.1 ++ U' x.2) z) = level (μ.prod (ν.prod τ)) f := by
      refine Eq.trans (congrArg (level _) ?_) (level_map (measurePreserving_prodAssoc μ ν τ) f)
      funext x
      simp only [f,watch,run,Function.comp_apply,word_append]
      rfl
    rw [eq,band_add,Nat.cast_add,Nat.cast_add,add_mul (_ + _),add_mul (j:ℝ),
      add_assoc (_ * _)]
    refine add_le_add (h.bound (ν.prod τ) (run φ U' z) (fun v => maps d (U' v.1) (hz v.2)) _) ?_
    refine mix_sum (μ := μ) (ν := ν.prod τ) f _ (fun x => ?_)
    obtain ⟨start,finish⟩ := cost_shift d P (U x) (h.low x) (h.high x)
    have same : (fun y => f (x,y)) = watch φ (P ++ U x) U' z := by
      funext y
      simp only [f,watch,run,Function.comp_apply,word_append]
    rw [same]
    exact (band_shift (ν.prod τ) (watch φ (P ++ U x) U' z) pos start finish).trans (add_le_add le_rfl (g.bound _ _ hz _))

end Good

end CutOverlaps.History.Oriented
