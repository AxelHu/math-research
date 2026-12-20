import MobiusOverlaps.Blocks

/-! Positive one-letter probabilities force positive cylinders.
Absolute continuity is used only from the independent cut law
to the actual law. -/

noncomputable section
open MeasureTheory Set
namespace MobiusOverlaps.Cuts.Process

variable {A : Type*} [MeasurableSpace A] (p : Process A)

def Positive := ∀ c : A, 0 < p.law.real {x | x 0 = c}

omit [MeasurableSpace A] in
theorem one_letter (v : Word A 1) : cylinder 0 v = {x | x 0 = v 0} := by
  ext x
  change block 0 1 x = v ↔ x 0 = v 0
  constructor
  · intro h
    simpa [block] using congrFun h 0
  · intro h
    funext i
    fin_cases i
    simpa [block] using h

omit [MeasurableSpace A] in
theorem append_letter {n : ℕ} (v : Word A (n+1)) :
    cylinder 0 v = cylinder 0 (fun i : Fin n => v i.castSucc) ∩
      cylinder n (fun _ : Fin 1 => v (Fin.last n)) := by
  ext x
  change block 0 (n+1) x = v ↔
    block 0 n x = (fun i => v i.castSucc) ∧ block n 1 x = (fun _ => v (Fin.last n))
  constructor
  · intro h
    constructor
    · exact funext fun i => congrFun h i.castSucc
    · funext i
      fin_cases i
      simpa [block] using congrFun h (Fin.last n)
  · rintro ⟨h,k⟩
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun h j) i
    simpa [block] using congrFun k 0

variable [MeasurableSingletonClass A] [Finite A]

theorem cylinder_pos (hp : p.Positive) {n : ℕ} (v : Word A n) :
    0 < p.law.real (cylinder 0 v) := by
  induction n with
  | zero =>
    have e : cylinder 0 v = univ := eq_univ_of_forall fun _ => Subsingleton.elim _ _
    rw [e,probReal_univ]
    exact zero_lt_one
  | succ n ih =>
    let u : Word A n := fun i => v i.castSucc
    let w : Word A 1 := fun _ => v (Fin.last n)
    have a := p.independent_tail (fun z : Word A n => z = u) w
    rw [one_letter w] at a
    have pos : 0 < (joint p.law n).real (cylinder 0 u ∩ cylinder n w) :=
      a.symm ▸ mul_pos (ih u) (hp (w 0))
    rw [append_letter]
    refine lt_of_le_of_ne measureReal_nonneg ?_
    intro h
    exact pos.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
      (p.cut_ac n ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h.symm)))

end MobiusOverlaps.Cuts.Process
