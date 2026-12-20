import RealMultipliers.Batch

/-! The real three-letter example, evaluated as holomorphic functions.
An Action records the image and the complex derivative at a real input. -/

noncomputable section
open Set
namespace RealMultipliers.Example

inductive Letter
  | R
  | F
  | G
  deriving DecidableEq

open Letter

instance : Fintype Letter := ⟨{R,F,G}, by intro i; cases i <;> simp⟩

def maps (r b c : ℝ) : Letter → ℂ → ℂ
  | R => fun z => r*z
  | F => fun z => r*z / (1+b*z)
  | G => fun z => r*z+c

structure Parameters (r b c : ℝ) : Prop where
  pos : 0 < r
  small : r < 1
  first : 0 < b
  second : 0 < c
  left : b < 1-r
  right : c < 1-r

structure Action (r b c : ℝ) (w : List Letter) (x y d : ℝ) : Prop where
  point : word (maps r b c) w x = (y : ℂ)
  derivative : HasDerivAt (word (maps r b c) w) (d : ℂ) (x : ℂ)

variable {r b c x y z d e : ℝ} {u v : List Letter}

theorem Action.append (h : Action r b c u y z d) (g : Action r b c v x y e) :
    Action r b c (u ++ v) x z (d*e) := by
  constructor
  · rw [word_append, Function.comp_apply, g.point, h.point]
  · rw [word_append, Complex.ofReal_mul]
    exact h.derivative.comp_of_eq _ g.derivative g.point.symm

theorem action_empty (r b c x : ℝ) : Action r b c [] x x 1 := by
  refine ⟨rfl, ?_⟩
  rw [Complex.ofReal_one]
  exact hasDerivAt_id _

theorem action_R (r b c x : ℝ) : Action r b c [R] x (r*x) r := by
  constructor
  · simp [word, maps]
  · simpa [word, maps] using (hasDerivAt_id (x:ℂ)).const_mul (r:ℂ)

theorem action_G (r b c x : ℝ) : Action r b c [G] x (r*x+c) r := by
  constructor
  · simp [word, maps]
  · simpa [word, maps] using ((hasDerivAt_id (x:ℂ)).const_mul (r:ℂ)).add_const (c:ℂ)

theorem action_F (A : Parameters r b c) (hx : 0 ≤ x) :
    Action r b c [F] x (r*x/(1+b*x)) (r/(1+b*x)^2) := by
  have hb := A.first
  have hn : (1:ℂ) + b*(x:ℂ) ≠ 0 := by
    exact_mod_cast (show 1+b*x ≠ (0:ℝ) by positivity)
  constructor
  · simp [word, maps]
  · have h1 := (hasDerivAt_id (x:ℂ)).const_mul (r:ℂ)
    have h2 := ((hasDerivAt_id (x:ℂ)).const_mul (b:ℂ)).const_add (1:ℂ)
    have hd := h1.div h2 hn
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_mul]
    convert hd using 1
    simp only [id_eq]
    ring

theorem action_repeat (r b c x : ℝ) (n : ℕ) :
    Action r b c (List.replicate n R) x (r^n*x) (r^n) := by
  induction n with
  | zero => simpa using action_empty r b c x
  | succ n ih =>
    rw [List.replicate_succ, pow_succ', mul_assoc]
    exact (action_R r b c _).append ih

theorem action_center (r b c x : ℝ) (e s : Bool) :
    Action r b c (if e = s then [G,R] else [R,G]) x
      ((if e = s then c else r*c) + r^2*x) (r^2) := by
  split
  · convert (action_G r b c _).append (action_R r b c x) using 1 <;> ring
  · convert (action_R r b c _).append (action_G r b c x) using 1 <;> ring

end RealMultipliers.Example
