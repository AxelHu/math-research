import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite upper certificate for a common switching word

F is the real envelope of a future word and G is its finite-place factor.
Different templates in a convex combination may use different, larger
finite-place states. The corner maps themselves need not be monotone.
-/

namespace InterpolationHeight

variable {Site Label Corner State : Type}

abbrev Box (J : Type) := J → ℝ

def scale (t : ℝ) (v : Box Site) : Box Site := fun j => t * v j

def blend (t : ℝ) (v u : Box Site) : Box Site :=
  fun j => t * v j + (1 - t) * u j

/-- The downward closure of the finite convex combinations of available vertices. -/
inductive Covered (available : Box Site → Prop) : Box Site → Prop
  | vertex {v} : available v → Covered available v
  | down {u v} : (∀ j, u j ≤ v j) → Covered available v → Covered available u
  | mix {t u v} : 0 ≤ t → t ≤ 1 → Covered available u → Covered available v →
      Covered available (blend t u v)

/-- Jensen's inequality on a downward convex hull, with a common
nonnegative multiplier for all vertices. -/
theorem Covered.bound {available : Box Site → Prop} {f : Box Site → ℝ}
    {m b : ℝ} (hm : 0 ≤ m)
    (mono : ∀ u v, (∀ j, u j ≤ v j) → f u ≤ f v)
    (conv : ∀ t u v, 0 ≤ t → t ≤ 1 → f (blend t u v) ≤ t * f u + (1-t) * f v)
    (base : ∀ v, available v → f v * m ≤ b)
    {v} (hv : Covered available v) : f v * m ≤ b := by
  induction hv with
  | vertex h => exact base _ h
  | down h _ ih => exact (mul_le_mul_of_nonneg_right (mono _ _ h) hm).trans ih
  | @mix t u v h0 h1 _ _ hu hv =>
    apply (mul_le_mul_of_nonneg_right (conv t u v h0 h1) hm).trans
    have p := mul_le_mul_of_nonneg_left hu h0
    have q := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h1)
    linarith

structure Envelope (Site Label Corner State : Type) where
  F : List Label → Box Site → ℝ
  G : List Label → State → ℝ
  map : Label → Corner → Box Site → Box Site
  next : Label → State → State
  factor : Label → State → ℝ
  wider : State → State → Prop
  nonnegF : ∀ w v, 0 ≤ F w v
  nonnegG : ∀ w h, 0 ≤ G w h
  monotone : ∀ w u v, (∀ j, u j ≤ v j) → F w u ≤ F w v
  convex : ∀ w t u v, 0 ≤ t → t ≤ 1 →
    F w (blend t u v) ≤ t * F w u + (1-t) * F w v
  homogeneous : ∀ w t v, 0 ≤ t → F w (scale t v) = t * F w v
  corner : ∀ l w v, ∃ e, F (l :: w) v ≤ F w (map l e v)
  box : ∀ l w h, G (l :: w) h ≤ factor l h * G w (next l h)
  compare : ∀ w h h', wider h h' → G w h ≤ G w h'
  factor_nonneg : ∀ l h, 0 ≤ factor l h

namespace Envelope
variable (E : Envelope Site Label Corner State)

/-- A step of the certificate can use any hull vertices whose finite-place
states dominate the successor. The same word w must be used in F and G. -/
theorem upper_bound (vertex : Box Site → State → Prop) (K C : ℝ) (pos : 0 < K)
    (empty : ∀ v h, vertex v h → E.F [] v * E.G [] h ≤ C)
    (closed : ∀ v h, vertex v h → ∀ l e,
      Covered (fun u => ∃ h', vertex u h' ∧ E.wider (E.next l h) h')
        (scale (E.factor l h / K) (E.map l e v)))
    (w : List Label) (v : Box Site) (h : State) (hv : vertex v h) :
    E.F w v * E.G w h ≤ C * K^w.length := by
  induction w generalizing v h with
  | nil => simpa using empty v h hv
  | cons l w ih =>
    obtain ⟨e, peak⟩ := E.corner l w v
    have hull := Covered.bound (E.nonnegG w (E.next l h))
      (E.monotone w) (E.convex w) (b := C * K ^ w.length) (by
        rintro u ⟨h', hu, hw⟩
        exact (mul_le_mul_of_nonneg_left (E.compare w _ _ hw) (E.nonnegF w u)).trans
          (ih u h' hu)) (closed v h hv l e)
    rw [E.homogeneous _ _ _ (div_nonneg (E.factor_nonneg _ _) pos.le)] at hull
    rw [List.length_cons, pow_succ, ← mul_assoc]
    apply (mul_le_mul peak (E.box l w h) (E.nonnegG _ _) (E.nonnegF _ _)).trans
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ pos] at hull
    exact le_trans (by ring_nf; exact le_rfl) hull

end Envelope
end InterpolationHeight
