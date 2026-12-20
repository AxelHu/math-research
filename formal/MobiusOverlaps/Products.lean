import MobiusOverlaps.Digits

/-! Freeness for the full maps, and the exact congruence on the
intrinsic circle. We compose from the left, so the first letter
is the outermost transformation. -/

noncomputable section
namespace MobiusOverlaps.Example
open Function

def compose {I X : Type} (f : I → X → X) : List I → X → X
  | [] => id
  | a :: w => f a ∘ compose f w

abbrev digits := compose digit
abbrev spins := compose spin
abbrev action := compose letter
abbrev eval := compose body

def restrictAxis (w : List Letter) : Option ℝ → Sphere :=
  action w ∘ Option.map axis

theorem eval_unit (w : List Bool) {x : Point} (hx : x ∈ unit) : eval w x ∈ unit := by
  induction w with
  | nil => exact hx
  | cons i w ih => exact maps_unit i ih

theorem digits_eval (w : List Bool) {x : Point} (hx : x ∈ unit) :
    digits w (some x) = some (eval w x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change digit i (digits w (some x)) = _
    rw [ih,digit_body i (eval_unit w hx)]
    rfl

theorem body_injective (i : Bool) {x y : Point} (hx : x ∈ unit) (hy : y ∈ unit)
    (eq : body i x = body i y) : x = y := by
  apply Option.some.inj
  apply digit_injective i
  rw [digit_body _ hx,digit_body _ hy,eq]

theorem eval_cancel (i j : Bool) (w z : List Bool) {x : Point} (hx : x ∈ unit)
    (h : eval (i::w) x = eval (j::z) x) : i = j ∧ eval w x = eval z x := by
  have wh := eval_unit w hx
  have zh := eval_unit z hx
  have a : i = j := first_digit wh zh h
  subst j
  exact ⟨rfl,body_injective i wh zh h⟩

theorem eval_level {x : Point} (hx : x ∈ unit) {w z : List Bool}
    (size : w.length = z.length) (h : eval w x = eval z x) : w = z := by
  induction w generalizing z with
  | nil => cases z <;> simp_all
  | cons i w ih =>
    cases z with
    | nil => simp at size
    | cons j z =>
      obtain ⟨rfl,eq⟩ := eval_cancel i j w z hx h
      exact congrArg (List.cons i) (ih (by simpa using size) eq)

theorem end_point : axis 1 ∈ unit := by simp [unit]

theorem misses_end (i : Bool) (w : List Bool) : eval (i::w) (axis 1) ≠ axis 1 := by
  intro e
  have h : sq (eval (i::w) (axis 1)) ≤ (7/12 : ℝ)^2 :=
    body_radius i (eval_unit w end_point)
  rw [e,sq_axis] at h
  norm_num at h

theorem digit_seed_free : Injective (fun w => eval w (axis 1)) := by
  intro w
  induction w with
  | nil =>
    rintro (_|⟨i,w⟩) h
    · rfl
    · exact (misses_end i w h.symm).elim
  | cons i w ih =>
    rintro (_|⟨j,z⟩) h
    · exact (misses_end i w h).elim
    obtain ⟨rfl,eq⟩ := eval_cancel i j w z end_point h
    exact congrArg (List.cons i) (ih eq)

theorem digits_injective (w : List Bool) : Injective (digits w) := by
  induction w with
  | nil => exact injective_id
  | cons a w ih => exact (digit_injective a).comp ih

theorem spin_digits (a : Bool) (w : List Bool) (x : Sphere) :
    spin a (digits w x) = digits w (spin a x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change spin a (digit i (digits w x)) = digit i (digits w (spin a x))
    rw [commute,ih]

theorem split_action (w : List Letter) (x : Sphere) :
    action w x = digits (w.map Prod.fst) (spins (w.map Prod.snd) x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change digit a.1 (spin a.2 (action w x)) =
      digit a.1 (digits (w.map Prod.fst) (spin a.2 (spins (w.map Prod.snd) x)))
    rw [ih,spin_digits]

theorem spins_finite (w : List Bool) (s : ℝ) (x : Normal.Vector) :
    spins w (some (s,x)) = some (s,Normal.product w x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change spin a (spins w (some (s,x))) = _
    rw [ih]
    rfl

theorem spins_axis (w : List Bool) (x : Option ℝ) :
    spins w (Option.map axis x) = Option.map axis x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change spin a (spins w _) = _
    rw [ih]
    cases x <;> simp [spin]

theorem restrict_eq (w : List Letter) :
    restrictAxis w = digits (w.map Prod.fst) ∘ Option.map axis := by
  funext x
  simp only [restrictAxis,comp_apply,split_action,spins_axis]

theorem same_restriction (w z : List Letter) :
    restrictAxis w = restrictAxis z ↔ w.map Prod.fst = z.map Prod.fst := by
  rw [restrict_eq,restrict_eq]
  constructor
  · intro eq
    have h := congrFun eq (some 1)
    simp only [comp_apply,Option.map_some,digits_eval _ end_point] at h
    exact digit_seed_free (Option.some.inj h)
  · exact fun eq => by rw [eq]

theorem word_ext {w z : List Letter} (fst : w.map Prod.fst = z.map Prod.fst)
    (snd : w.map Prod.snd = z.map Prod.snd) : w = z := by
  induction w generalizing z with
  | nil => simpa using fst
  | cons a w ih =>
    cases z with
    | nil => simp at fst
    | cons b z =>
      simp only [List.map_cons,List.cons.injEq] at fst snd
      rw [Prod.ext fst.1 snd.1,ih fst.2 snd.2]

theorem full_free : Injective action := by
  intro w z eq
  have dig := (same_restriction w z).mp (by unfold restrictAxis; rw [eq])
  have h := congrFun eq (some (0,Normal.seed ℝ))
  rw [split_action,split_action,dig,spins_finite,spins_finite] at h
  have h' := Option.some.inj (digits_injective _ h)
  exact word_ext dig (Normal.seed_free (congrArg Prod.snd h'))

end MobiusOverlaps.Example
