import CutOverlaps.SpreadApplication

/-! An event cost that can be added across the two
children of a binary test without exceeding the parent
cost. The test itself may depend on the parent. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Dictionary.Narrow

structure Bill (Ω : Type*) where
  cost : Set Ω → ℝ
  nn : ∀ C, 0 ≤ cost C
  join : ∀ C A, cost (C ∩ A) + cost (C ∩ Aᶜ) ≤ cost C

namespace Bill

variable {Ω J : Type*}

instance : CoeFun (Bill Ω) (fun _ => Set Ω → ℝ) := ⟨Bill.cost⟩

def empty (Ω : Type*) : Bill Ω where
  cost _ := 0
  nn _ := le_rfl
  join _ _ := by simp

def plus (B D : Bill Ω) : Bill Ω where
  cost C := B C + D C
  nn C := add_nonneg (B.nn C) (D.nn C)
  join C A := by
    linarith only [B.join C A,D.join C A]

def times (B : Bill Ω) (r : ℝ) (pos : 0 ≤ r) : Bill Ω where
  cost C := r * B C
  nn C := mul_nonneg pos (B.nn C)
  join C A := by
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (B.join C A) pos

def family (T : Finset J) (B : J → Bill Ω) : Bill Ω where
  cost C := ∑ i ∈ T, B i C
  nn C := Finset.sum_nonneg fun i _ => (B i).nn C
  join C A := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (B i).join C A

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]

def mass (μ : Measure Ω) [IsFiniteMeasure μ] : Bill Ω where
  cost := μ.real
  nn _ := measureReal_nonneg
  join C A := by
    have same : (C ∩ A) ∪ (C ∩ Aᶜ) = C := by ext; simp
    have disj : Disjoint (C ∩ A) (C ∩ Aᶜ) :=
      disjoint_left.mpr fun _ h g => g.2 h.2
    rw [←measureReal_union disj (Set.toFinite _).measurableSet,same]

end Bill
end CutOverlaps.Dictionary.Narrow
