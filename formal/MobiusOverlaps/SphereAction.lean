import MobiusOverlaps.Coordinates

/-! The actual maps on four-space with a point at infinity. The special
conformal transformation is defined by two inversions and a translation.
In particular its values at zero and infinity are part of the action. -/

noncomputable section
namespace MobiusOverlaps.Example
open Normal Function

def invert : Sphere → Sphere
  | none => some 0
  | some x => if x = 0 then none else some ((sq x)⁻¹ • x)

def shift (r : ℝ) := Option.map (fun x : Point => x + axis r)
def shrink := Option.map (fun x : Point => (1/16 : ℝ) • x)
def spin (a : Bool) := Option.map (rotate a)
def twist := invert ∘ shift (-1/4) ∘ invert

def digit (i : Bool) : Sphere → Sphere :=
  if i then shift (1/2) ∘ shrink ∘ twist else shrink

abbrev Letter := Bool × Bool

def letter (a : Letter) := digit a.1 ∘ spin a.2

theorem inverse_square {x : Point} (hx : x ≠ 0) :
    sq ((sq x)⁻¹ • x) = (sq x)⁻¹ := by
  rw [sq_scale]
  have h := (sq_positive hx).ne'
  field_simp

theorem invert_twice : Involutive invert := by
  rintro (_|x)
  · simp [invert]
  by_cases hx : x = 0
  · simp [hx,invert]
  have h : (sq x)⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero (sq_positive hx).ne') hx
  simp only [invert,if_neg hx,if_neg h,inverse_square hx,inv_inv,
    smul_inv_smul₀ (sq_positive hx).ne']

theorem lift_injective {f : Point → Point} (hf : Injective f) :
    Injective (Option.map f) := by
  rintro (_|x) (_|y) <;> simp [hf.eq_iff]

theorem shift_injective (r : ℝ) : Injective (shift r) :=
  lift_injective fun _ _ h => add_right_cancel h

theorem shrink_injective : Injective shrink := by
  apply lift_injective
  intro x y h
  have h' := congrArg (fun v : Point => (16 : ℝ) • v) h
  simpa [smul_smul] using h'

theorem digit_injective (i : Bool) : Injective (digit i) := by
  cases i
  · exact shrink_injective
  · have h := invert_twice.injective
    exact (shift_injective _).comp
      (shrink_injective.comp (h.comp ((shift_injective _).comp h)))

theorem letter_injective (a : Letter) : Injective (letter a) :=
  (digit_injective _).comp (lift_injective (rotate_injective _))

theorem spin_invert (a : Bool) (x : Sphere) : spin a (invert x) = invert (spin a x) := by
  cases x with
  | none => simp [spin,invert]
  | some x =>
    have h : rotate a x = 0 ↔ x = 0 := by
      exact ⟨fun e => rotate_injective a (e.trans (rotate_zero a).symm),
        fun e => by rw [e,rotate_zero]⟩
    by_cases z : x = 0
    · simp [z,spin,invert]
    · simp [spin,invert,h,z,rotate_sq,rotate_scale]

theorem spin_shift (a : Bool) (r : ℝ) (x : Sphere) :
    spin a (shift r x) = shift r (spin a x) := by
  cases x <;> simp [spin,shift,rotate_add_axis]

theorem spin_shrink (a : Bool) (x : Sphere) :
    spin a (shrink x) = shrink (spin a x) := by
  cases x <;> simp [spin,shrink,rotate_scale]

theorem spin_twist (a : Bool) (x : Sphere) :
    spin a (twist x) = twist (spin a x) := by
  simp only [twist,comp_apply,spin_invert,spin_shift]

theorem commute (a i : Bool) (x : Sphere) :
    spin a (digit i x) = digit i (spin a x) := by
  cases i <;> simp [digit,spin_twist,spin_shift,spin_shrink]

theorem twist_zero : twist (some 0) = some 0 := by
  simp [twist,shift,invert]

theorem twist_infinity : twist none = some (axis (-4)) := by
  have hz : axis (-1/4) ≠ 0 := by
    intro h
    have e := congrArg Prod.fst h
    norm_num [axis] at e
  simp only [twist,Function.comp_apply,invert,shift,Option.map_some,zero_add,
    if_neg hz,sq_axis,Option.some.injEq]
  ext <;> norm_num [axis]

theorem no_common_fixed : ¬ ∃ x : Sphere, ∀ a : Letter, letter a x = x := by
  rintro ⟨x,hx⟩
  have h0 := hx (false,false)
  have h1 := hx (true,false)
  cases x with
  | none => simp [letter,digit,spin,twist_infinity,shrink,shift] at h1
  | some x =>
    have eq : (1/16 : ℝ) • rotate false x = x := Option.some.inj h0
    have z : x = 0 := by
      by_contra nz
      have h := congrArg sq eq
      rw [sq_scale,rotate_sq] at h
      linarith [sq_positive nz]
    subst x
    simp [letter,digit,spin,twist_zero,shrink,shift,axis] at h1

end MobiusOverlaps.Example
