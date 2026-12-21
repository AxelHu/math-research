import ConicDetection.Layouts

/-!
# Evaluating a candidate in scalar coordinates

The row at infinity matches identically. At a finite site only
products of linear factors need to be compared.
-/

namespace ConicDetection.Four

open PhaseDetection.Refinement

variable {F : Type*} [Field F] {l : Layout} {q : Sites F} {s x y z : F}

def val (q : Sites F) (p : Fin 7 × Fin 7) (w t : F) : F :=
  w * (t - q.aff p.1) * (t - q.aff p.2)

def lhs (l : Layout) (q : Sites F) (s x y z t : F) : Fin 4 → F :=
  ![s*t, val q (leftPair l 0) x t, val q (leftPair l 1) y t, val q (leftPair l 2) z t]

def rhs (q : Sites F) (s x y z t : F) : Fin 4 → F :=
  ![0, s*t + val q (rightPair 0) x t, s*t + val q (rightPair 1) y t,
       s*t + val q (rightPair 2) z t]

private theorem eval_axis (t s : F) : eval (some t) (axis s) = s*t := by simp [axis]

private theorem eval_scaled (t w : F) (p : Fin 7 × Fin 7) :
    eval (some t) (w • poly q p) = val q p w t := by
  rw [map_smul, smul_eq_mul, poly, eval_chord, val, mul_assoc]

private theorem eval_left (i : Fin 4) (t : F) :
    eval (some t) (inputs l q s ![x,y,z] i) = lhs l q s x y z t i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact eval_axis t s
  · rw [inputs, Fin.cons_succ, eval_scaled]
    fin_cases j <;> rfl

private theorem eval_right (i : Fin 4) (t : F) :
    eval (some t) (outputs q s ![x,y,z] i) = rhs q s x y z t i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact map_zero _
  · rw [outputs, Fin.cons_succ, map_add, eval_axis, eval_scaled]
    fin_cases j <;> rfl

theorem fits_of_scalars
    (h : ∀ (r : Fin 7) (i : Fin 4), lhs l q s x y z (q.aff r) i =
      rhs q s x y z (q.aff r) (forward l r.succ i)) :
    Fits l q s ![x,y,z] := by
  intro t i
  refine Fin.cases ?_ (fun j => ?_) t
  · have he : forward l 0 i = i := by cases l <;> fin_cases i <;> decide
    rw [he, Sites.pts, Fin.cons_zero, eval_inf, eval_inf]
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · simp [inputs, outputs, axis, poly, chord]
  · rw [Sites.pts, Fin.cons_succ, eval_left, eval_right]
    exact h j i

def mid (q : Sites F) (p : Fin 7 × Fin 7) (w : F) : F :=
  w * -(q.aff p.1 + q.aff p.2)

def delta (l : Layout) (q : Sites F) (s x y z : F) : F :=
  s^2 + (mid q (leftPair l 0) x)^2 + (mid q (leftPair l 1) y)^2 +
    (mid q (leftPair l 2) z)^2 - ((s+mid q (rightPair 0) x)^2 +
    (s+mid q (rightPair 1) y)^2 + (s+mid q (rightPair 2) z)^2)

theorem defect_formula (l : Layout) (q : Sites F) (s x y z : F) :
    defect (phase F) (inputs l q s ![x,y,z]) (outputs q s ![x,y,z]) =
    delta l q s x y z := by
  rw [defect, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [phase_apply, delta, sq]
  change _ - (0 * 0 + _ + _ + _) = _
  rw [zero_mul, zero_add]
  rfl

end ConicDetection.Four
