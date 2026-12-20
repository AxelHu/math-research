import MobiusOverlaps.SphereAction

/-! Closed-ball formula and the exact two-point identity for the
special conformal factor with parameter e/4. -/

noncomputable section
namespace MobiusOverlaps.Example

def den (x : Point) := 1 - x.1/2 + sq x/16

def num (x : Point) := x - axis (sq x/4)

def special (x : Point) := (den x)⁻¹ • num x

theorem denominator_bounds {x : Point} (hx : x ∈ unit) :
    9/16 ≤ den x ∧ den x ≤ 25/16 := by
  obtain ⟨a,b⟩ := unit_coord hx
  change sq x ≤ 1 at hx
  unfold den
  constructor
  · nlinarith [first_le x,sq_nonneg (x.1-1)]
  · linarith

theorem den_pos {x : Point} (hx : x ∈ unit) : 0 < den x :=
  lt_of_lt_of_le (by norm_num) (denominator_bounds hx).1

theorem numerator_square (x : Point) : sq (num x) = sq x * den x := by
  rw [num,sq_axis_sub,den]
  ring

theorem special_square {x : Point} (hx : x ∈ unit) :
    sq (special x) = sq x / den x := by
  rw [special,sq_scale,numerator_square]
  have h := (den_pos hx).ne'
  field_simp

theorem scaled_num {x : Point} (hx : x ≠ 0) :
    (sq x)⁻¹ • x + axis (-1/4) = (sq x)⁻¹ • num x := by
  rw [num,smul_sub]
  have h : (sq x)⁻¹ • axis (sq x / 4) = axis (1/4) := by
    have p := (sq_positive hx).ne'
    ext <;> simp [axis]
    field_simp
  rw [h]
  ext <;> simp [axis]
  ring

theorem twist_formula {x : Point} (hx : x ∈ unit) :
    twist (some x) = some (special x) := by
  by_cases zero : x = 0
  · rw [zero,twist_zero]
    simp [special,num,axis]
    rfl
  let y := (sq x)⁻¹ • x + axis (-1/4)
  have hp := sq_positive zero
  have hd := den_pos hx
  have q : sq y = den x / sq x := by
    unfold y
    rw [scaled_num zero,sq_scale,numerator_square]
    field_simp
  have nz : y ≠ 0 := by
    intro z
    rw [z,sq_zero] at q
    exact (div_pos hd hp).ne q
  simp only [twist,Function.comp_apply,invert,if_neg zero,shift,Option.map_some]
  change (if y = 0 then none else some ((sq y)⁻¹ • y)) = some _
  rw [if_neg nz,Option.some.injEq,q]
  unfold y special
  rw [scaled_num zero,smul_smul]
  congr 1
  field_simp

theorem numerator_dot (x y : Point) :
    dot (num x) (num y) = dot x y - (x.1*sq y+y.1*sq x)/4 + sq x*sq y/16 := by
  simp [dot,num,axis]
  ring

theorem special_distance {x y : Point} (hx : x ∈ unit) (hy : y ∈ unit) :
    sq (special x-special y) = sq (x-y) / (den x * den y) := by
  rw [sq_sub,special_square hx,special_square hy,special,special,
    dot_scale,numerator_dot,sq_sub]
  have dx := (den_pos hx).ne'
  have dy := (den_pos hy).ne'
  field_simp
  unfold den
  ring

theorem special_bound {x : Point} (hx : x ∈ unit) : sq (special x) ≤ (4/3 : ℝ)^2 := by
  rw [special_square hx,div_le_iff₀ (den_pos hx)]
  linarith [(denominator_bounds hx).1,show sq x ≤ 1 from hx]

end MobiusOverlaps.Example
