import CutOverlaps.LastCut

/-! Write the exact path supplied to the test as a function of
the prescribed W,H, a sampled G word, and an independent tail. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles

variable {A : Type*} [MeasurableSpace A] {b m l : ℕ}

def segment (m : ℕ) (z : Word A l × Path A) : Path A := fun i =>
  if hi : (m:ℤ) ≤ i ∧ i < ((m+l:ℕ):ℤ)
  then z.1 ⟨(i-m).toNat,by omega⟩
  else z.2 (i-((m+l:ℕ):ℤ))

theorem measurable_segment (m l : ℕ) :
    Measurable (segment (A := A) (l := l) m) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : (m:ℤ) ≤ i ∧ i < ((m+l:ℕ):ℤ)
  · simp only [segment,dif_pos hi]
    exact (measurable_pi_apply _).comp measurable_fst
  simp only [segment,dif_neg hi]
  exact (measurable_pi_apply _).comp measurable_snd

variable [Nonempty A]

def frame (u : Word A b) (H : Word A m) (z : Word A l × Path A) :=
  place u (insertWord H (segment m z))

theorem measurable_frame (u : Word A b) (H : Word A m) (l : ℕ) :
    Measurable (frame (l := l) u H) :=
  (measurable_place _).comp ((measurable_insert _).comp (measurable_segment _ _))

omit [MeasurableSpace A] in
theorem frame_eq (u : Word A b) (H : Word A m) (l : ℕ) (x y : Path A) :
    frame u H (block m l x,shift ((m+l:ℕ):ℤ) y) =
      place u (insertWord H (splice ((m+l:ℕ):ℤ) (x,y))) := by
  unfold frame
  apply congrArg (place u)
  funext i
  by_cases first : i < (m:ℤ)
  · simp only [insertWord,splice,first,if_true]
  simp only [insertWord,splice,first,if_false]
  by_cases last : i < ((m+l:ℕ):ℤ)
  · have inside : (m:ℤ) ≤ i ∧ i < ((m+l:ℕ):ℤ) := ⟨not_lt.mp first,last⟩
    rw [segment,dif_pos inside]
    simp only [block,last,if_true]
    rw [show (m:ℤ) + (↑(i-m).toNat:ℤ) = i by omega]
  have outside : ¬ ((m:ℤ) ≤ i ∧ i < ((m+l:ℕ):ℤ)) := fun h => last h.2
  rw [segment,dif_neg outside]
  simp only [shift,sub_add_cancel,last,if_false]

end CutOverlaps.Angles
