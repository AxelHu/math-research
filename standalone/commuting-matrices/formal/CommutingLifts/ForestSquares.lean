module
public import CommutingLifts.TraceForest
public import CommutingLifts.DualFamily
public import CommutingLifts.Product
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.EquivFin

/-!
# Solving the full system on a forest
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix Tensor

namespace Network

variable {E V I K : Type*} [Field K] [Fintype I]

variable [CharP K 2] {s t : E → V}

lemma frobenius_compatible (s t : E → V) (A : V → Matrix I I K) :
    Compatible s t (sqEntries ∘ A) ↔ Compatible s t A := by
  simp only [Compatible,Function.comp_apply,sq_commute]

variable [Fintype V] [Fintype E]

/-- Square the trace pairing and use the forest identity for the Frobenius
twist. The dual variables need not themselves have square roots. -/
theorem solve_forest [LinearOrder I] (hc : Cuts s t) {A : V → Matrix I I K}
    (h : Compatible s t A) :
    ∃ Y, derivative s t (sqEntries ∘ A) Y = fun i => defect (A (s i)) (A (t i)) := by
  classical
  apply solve
  intro Z hz
  have he := forest_trace hc ((frobenius_compatible s t A).mpr h) hz
  simp only [Function.comp_apply,sq_defect,← sq_mul,sq_trace] at he
  apply frobenius_inj K 2
  rw [map_sum,map_zero]
  exact he

variable {R : Type*} [CommRing R] {f : R →+* K}

def Lifts (f : R →+* K) (s t : E → V) (A : V → Matrix I I K) : Prop :=
  ∃ B : V → Matrix I I R, (∀ v, (B v).map f = A v) ∧ Compatible s t B

theorem squares (hf : Thickening f) (hc : Cuts s t)
    {A : V → Matrix I I K} (h : Compatible s t A) : Lifts f s t (sqEntries ∘ A) := by
  let orderI := LinearOrder.lift' _ (Fintype.equivFin I).injective
  obtain ⟨Y,hY⟩ := solve_forest hc h
  choose U hU using fun v => hf.matrix_onto (A v)
  choose W hW using fun v => hf.matrix_onto (Y v)
  refine ⟨fun v => adjust (U v) (W v),?_,?_⟩
  · intro v
    rw [map_adjust,hU]
    rfl
  · intro i
    apply hf.adjust_commute
    · rw [hU,hU]
      exact h i
    · rw [hU,hU,hW,hW]
      exact congrFun hY i

theorem squares_only (hf : Thickening f) (hc : Cuts s t) {A : V → Matrix I I K}
    (h : Compatible s t A) (hs : ∀ v i j, IsSquare (A v i j)) : Lifts f s t A := by
  choose B hB using fun v => exists_sq_entries (hs v)
  have he : sqEntries ∘ B = A := funext hB
  rw [← he] at h ⊢
  exact squares hf hc ((frobenius_compatible _ _ _).mp h)

end Network

end
end CommutingLifts
