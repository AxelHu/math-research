import MobiusOverlaps.Mutual

/-! A positive-probability finite word may be forced at any
integer position without changing null sets on the exterior.
Insertions are deterministic maps of the original path space. -/

noncomputable section
open MeasureTheory Set
namespace MobiusOverlaps.Cuts

variable {A : Type*} {a : ℕ}

def occurrence (b : ℤ) (v : Word A a) : Set (Path A) :=
  {x | ∀ i : Fin a, x (b + i.val) = v i}

def replaceWord (b : ℤ) (v : Word A a) (x : Path A) : Path A :=
  fun j => if h : b ≤ j ∧ j < b+a then v ⟨(j-b).toNat,by omega⟩ else x j

theorem occurrence_shift (b : ℤ) (v : Word A a) :
    occurrence b v = shift b ⁻¹' cylinder 0 v := by
  ext x
  change (∀ i : Fin a, x (b + i.val) = v i) ↔ block 0 a (shift b x) = v
  rw [funext_iff]
  simp [block,shift,add_comm]

theorem replaced (b : ℤ) (v : Word A a) (x : Path A) :
    replaceWord b v x ∈ occurrence b v := by
  intro i
  unfold replaceWord
  rw [dif_pos (show b ≤ b + (i.val:ℤ) ∧ b + (i.val:ℤ) < b+a by omega)]
  congr 1
  ext
  simp

theorem replaced_fixed {b : ℤ} {v : Word A a} {x : Path A} (h : x ∈ occurrence b v) :
    replaceWord b v x = x := by
  funext j
  unfold replaceWord
  split
  · rename_i hj
    let i : Fin a := ⟨(j-b).toNat,by omega⟩
    have e := h i
    rw [show b + (i.val:ℤ) = j by dsimp [i]; omega] at e
    exact e.symm
  · rfl

theorem nested_splice {b : ℤ} {v : Word A a} {u : Path A} (hu : u ∈ occurrence b v)
    (x y : Path A) :
    splice b (x,splice (b+a) (u,y)) = replaceWord b v (splice b (x,y)) := by
  funext j
  have fixed := congrFun (replaced_fixed hu) j
  by_cases l : j < b
  · simp [splice,replaceWord,l,show ¬b ≤ j by omega]
  by_cases r : j < b+a
  · have h := And.intro (not_lt.mp l) r
    simp only [splice,if_neg l,if_pos r,replaceWord,dif_pos h] at fixed ⊢
    exact fixed.symm
  · simp [splice,replaceWord,l,r]

variable [MeasurableSpace A]

theorem measurable_replaceWord (b : ℤ) (v : Word A a) : Measurable (replaceWord b v) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : b ≤ j ∧ j < b+a
  · simp only [replaceWord,dif_pos h]
    exact measurable_const
  · simp only [replaceWord,dif_neg h]
    exact measurable_pi_apply j

theorem measurable_occurrence [MeasurableSingletonClass A] (b : ℤ) (v : Word A a) :
    MeasurableSet (occurrence b v) := by
  rw [occurrence_shift]
  exact (cylinder_measurable _ _).preimage (measurable_shift b)

end MobiusOverlaps.Cuts
