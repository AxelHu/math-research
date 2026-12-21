import ConicDetection.Conic

/-!
# Projective coordinates and changes of variables

The normalized coordinate sends the chosen triple to infinity, zero, one.
Evaluation of a pulled-back form acquires a nonzero site factor, shared
by every row of both tables.
-/

namespace ConicDetection

open PhaseDetection.Refinement

variable {F : Type*} [Field F]

def first : Option F → F
  | none => 0
  | some _ => 1

def second : Option F → F
  | none => 1
  | some t => t

def bracket (x y : Option F) : F := second x * first y - first x * second y

@[simp] theorem bracket_zero (x y : Option F) : bracket x y = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [bracket, first, second, sub_eq_zero]

/-- A binary substitution (S,T) ↦ (uS+vT,wS+zT). -/
structure Frame (F : Type*) where
  u : F
  v : F
  w : F
  z : F

namespace Frame

variable (g : Frame F)

def det : F := g.u*g.z-g.v*g.w

def adj : Frame F := ⟨g.z,-g.v,-g.w,g.u⟩

def top (t : Option F) := g.u * first t + g.v * second t

def bot (t : Option F) := g.w * first t + g.z * second t

variable [DecidableEq F]

def act (t : Option F) : Option F := if g.top t = 0 then none else some (g.bot t / g.top t)

def scale (t : Option F) : F := if g.top t = 0 then g.bot t else g.top t

theorem scale_ne (hg : g.det ≠ 0) (t : Option F) : g.scale t ≠ 0 := by
  unfold scale
  split
  next h =>
    intro h'
    apply hg
    cases t <;> simp [top, bot, first, second] at h h' <;> simp [det,h,h']
    linear_combination g.z * h - g.v * h'
  next h => exact h

theorem top_eq (t : Option F) : g.top t = g.scale t * first (g.act t) := by
  by_cases h : g.top t = 0 <;> simp [act, scale, first, h]

theorem bot_eq (t : Option F) : g.bot t = g.scale t * second (g.act t) := by
  by_cases h : g.top t = 0
  · simp [act, scale, second, h]
  · simp [act, scale, second, h, mul_div_cancel₀]

theorem injective (hg : g.det ≠ 0) : Function.Injective g.act := by
  intro x y h
  apply (bracket_zero x y).mp
  apply mul_left_cancel₀ hg
  have he : g.det * bracket x y = g.bot x * g.top y - g.top x * g.bot y := by
    simp only [det, bracket, top, bot]
    ring
  rw [he, top_eq, bot_eq, top_eq, bot_eq, h]
  ring

/-- Coefficients of X after substitution. -/
def pull (X : Quad F) : Quad F :=
  (X.1*g.u^2 + X.2.1*g.u*g.w + X.2.2*g.w^2,
   2*X.1*g.u*g.v + X.2.1*(g.u*g.z+g.v*g.w) + 2*X.2.2*g.w*g.z,
   X.1*g.v^2 + X.2.1*g.v*g.z + X.2.2*g.z^2)

theorem eval_pull (X : Quad F) (t : Option F) :
    eval t (g.pull X) = g.scale t ^ 2 * eval (g.act t) X := by
  have h : eval t (g.pull X) =
      X.1*g.top t^2 + X.2.1*g.top t*g.bot t + X.2.2*g.bot t^2 := by
    cases t <;> simp [top, bot, first, second, pull]; ring
  rw [h, top_eq, bot_eq]
  cases g.act t <;> simp [first,second] <;> ring

omit [DecidableEq F] in
theorem pull_adj (X : Quad F) : g.pull (g.adj.pull X) = (g.det ^ 2) • X := by
  ext <;> simp [pull, adj, det] <;> ring

variable {I J : Type*} {sites : J → Option F} {π τ : J → Equiv.Perm I} {X Y : I → Quad F}

theorem match_pull (hg : g.det ≠ 0) :
    Match (read sites) π τ (g.pull ∘ X) (g.pull ∘ Y) ↔
    Match (read (g.act ∘ sites)) π τ X Y := by
  simp only [Match, read, Function.comp_apply, eval_pull,
    mul_right_inj' (pow_ne_zero 2 (g.scale_ne hg _))]

end Frame

/-- The two homogeneous coordinates have the common scalar convention
of the determinant cross-ratio formula, including at infinity. -/
def normalization (x y z : Option F) : Frame F :=
  ⟨-second x * bracket z y, first x * bracket z y,
   -second y * bracket z x, first y * bracket z x⟩

theorem normalization_det {x y z : Option F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (normalization x y z).det ≠ 0 := by
  have he : (normalization x y z).det = -bracket x y * bracket z y * bracket z x := by
    simp only [normalization, Frame.det, bracket]
    ring
  rw [he]
  simp [hxy, hxz.symm, hyz.symm]

variable [DecidableEq F]

theorem cross_ratio (x y z t : Option F) :
    (normalization x y z).act t =
      if bracket t x * bracket z y = 0 then none
      else some (bracket t y * bracket z x / (bracket t x * bracket z y)) := by
  have htop : (normalization x y z).top t = bracket t x * bracket z y := by
    simp only [Frame.top, normalization, bracket]
    ring
  have hbot : (normalization x y z).bot t = bracket t y * bracket z x := by
    simp only [Frame.bot, normalization, bracket]
    ring
  rw [Frame.act, htop, hbot]

theorem normalizes {x y z : Option F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (normalization x y z).act x = none ∧
    (normalization x y z).act y = some 0 ∧
    (normalization x y z).act z = some 1 := by
  have hz : bracket z x * bracket z y ≠ 0 := by simp [hxz.symm,hyz.symm]
  simp only [cross_ratio]
  constructor
  · simp
  constructor
  · simp [hxy.symm, hyz.symm]
  · rw [if_neg hz, mul_comm (bracket z y), div_self hz]

end ConicDetection
