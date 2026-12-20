import MobiusOverlaps.Rotations
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Four real coordinates and the squared Euclidean distance.
The first coordinate is axial. The last three carry the free
rotations. All formulae use the Euclidean quadratic form. -/

noncomputable section
namespace MobiusOverlaps.Example
open Normal

abbrev Point := ℝ × Vector
abbrev Sphere := Option Point

def sq (x : Point) := x.1^2 + norm2 x.2

def dot (x y : Point) :=
  x.1*y.1 + x.2.1*y.2.1 + x.2.2.1*y.2.2.1 + x.2.2.2*y.2.2.2

def unit : Set Point := {x | sq x ≤ 1}

def axis (r : ℝ) : Point := (r,0)

theorem first_le (x : Point) : x.1^2 ≤ sq x := by
  unfold sq norm2
  exact le_add_of_nonneg_right (by positivity)

theorem norm_nonneg (x : Point) : 0 ≤ sq x :=
  (sq_nonneg x.1).trans (first_le x)

@[simp] theorem sq_zero : sq (0 : Point) = 0 := by
  simp [sq,norm2]

@[simp] theorem sq_axis (r : ℝ) : sq (axis r) = r^2 := by
  simp [axis,sq,norm2]

theorem sq_positive {x : Point} (h : x ≠ 0) : 0 < sq x := by
  rcases x with ⟨a,b,c,d⟩
  unfold sq norm2
  dsimp only
  by_contra! bad
  have a0 : a = 0 := by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have b0 : b = 0 := by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d]
  have c0 : c = 0 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d]
  have d0 : d = 0 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]
  exact h (by subst a b c d; rfl)

theorem sq_scale (r : ℝ) (x : Point) : sq (r • x) = r^2 * sq x := by
  simp [sq,norm2]
  ring

theorem dot_scale (r s : ℝ) (x y : Point) :
    dot (r • x) (s • y) = r*s*dot x y := by
  simp [dot]
  ring

theorem sq_sub (x y : Point) : sq (x-y) = sq x + sq y - 2*dot x y := by
  simp [sq,norm2,dot]
  ring

theorem sq_axis_sub (x : Point) (r : ℝ) :
    sq (x - axis r) = sq x - 2*x.1*r + r^2 := by
  rw [sq_sub,sq_axis]
  simp [dot,axis]
  ring

theorem sq_axis_add (x : Point) (r : ℝ) :
    sq (x + axis r) = sq x + 2*x.1*r + r^2 := by
  have h : x + axis r = x - axis (-r) := by ext <;> simp [axis]
  rw [h,sq_axis_sub]
  ring

theorem coord_bound {x : Point} {r : ℝ} (hr : 0 ≤ r) (h : sq x ≤ r^2) :
    -r ≤ x.1 ∧ x.1 ≤ r := by
  have q := (first_le x).trans h
  exact abs_le.mp ((sq_le_sq₀ (abs_nonneg x.1) hr).mp (by rwa [sq_abs]))

theorem unit_coord {x : Point} (h : x ∈ unit) : -1 ≤ x.1 ∧ x.1 ≤ 1 :=
  coord_bound zero_le_one (by simpa only [one_pow] using (show sq x ≤ 1 from h))

def rotate (a : Bool) (x : Point) : Point := (x.1,turn a x.2)

theorem rotate_sq (a : Bool) (x : Point) : sq (rotate a x) = sq x := by
  simp [rotate,sq,turn_norm]

@[simp] theorem rotate_axis (a : Bool) (r : ℝ) : rotate a (axis r) = axis r := by
  simp [rotate,axis]

@[simp] theorem rotate_zero (a : Bool) : rotate a 0 = 0 := by
  simp [rotate]

theorem rotate_scale (a : Bool) (r : ℝ) (x : Point) :
    rotate a (r • x) = r • rotate a x := by
  ext <;> simp [rotate,turn_scale]

theorem rotate_sub (a : Bool) (x y : Point) :
    rotate a (x-y) = rotate a x - rotate a y := by
  ext <;> simp [rotate,turn_sub]

theorem rotate_injective (a : Bool) : Function.Injective (rotate a) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have a1 := congrArg Prod.fst h
  have a2 := congrArg Prod.snd h
  exact Prod.ext a1 (turn_injective a a2)

theorem rotate_add_axis (a : Bool) (x : Point) (r : ℝ) :
    rotate a (x + axis r) = rotate a x + axis r := by
  simp [rotate,axis]

end MobiusOverlaps.Example
