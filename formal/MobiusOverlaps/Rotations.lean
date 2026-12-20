import MobiusOverlaps.MatrixResidues
import Mathlib.Data.Real.Basic

/-! Exact real rotations and their cleared integer numerators.
The vector (1,1,0) distinguishes every finite spelling, including
spellings of different lengths. -/

noncomputable section
namespace MobiusOverlaps.Normal

abbrev Vector := Triple ℝ

def norm2 (v : Vector) : ℝ := v.1^2 + v.2.1^2 + v.2.2^2

def turn (a : Bool) (v : Vector) : Vector := (1/5 : ℝ) • numerator a v

def undo (a : Bool) (v : Vector) : Vector :=
  if a then ((3*v.1 - 4*v.2.2)/5, v.2.1, (4*v.1 + 3*v.2.2)/5)
  else (v.1,(3*v.2.1 + 4*v.2.2)/5,(-4*v.2.1 + 3*v.2.2)/5)

theorem undo_turn (a : Bool) (v : Vector) : undo a (turn a v) = v := by
  cases a <;> ext <;> simp [undo,turn,numerator] <;> ring

theorem turn_undo (a : Bool) (v : Vector) : turn a (undo a v) = v := by
  cases a <;> ext <;> simp [undo,turn,numerator] <;> ring

theorem turn_injective (a : Bool) : Function.Injective (turn a) :=
  Function.LeftInverse.injective (undo_turn a)

theorem turn_norm (a : Bool) (v : Vector) : norm2 (turn a v) = norm2 v := by
  cases a <;> simp [norm2,turn,numerator] <;> ring

theorem turn_scale (a : Bool) (c : ℝ) (v : Vector) :
    turn a (c • v) = c • turn a v := by
  cases a <;> ext <;> simp [turn,numerator] <;> ring

theorem turn_sub (a : Bool) (v w : Vector) :
    turn a (v-w) = turn a v - turn a w := by
  cases a <;> ext <;> simp [turn,numerator] <;> ring

@[simp] theorem turn_zero (a : Bool) : turn a 0 = 0 := by
  simpa using turn_scale a 0 0

def product : List Bool → Vector → Vector
  | [] => id
  | a :: w => turn a ∘ product w

def embed (v : Triple ℤ) : Vector := (v.1,v.2.1,v.2.2)

theorem embed_injective : Function.Injective embed := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩
  simp [embed]

theorem embed_step (a : Bool) (v : Triple ℤ) :
    embed (numerator a v) = (5 : ℝ) • turn a (embed v) := by
  cases a <;> ext <;> simp [embed,turn,numerator]

theorem denominator (w : List Bool) :
    embed (orbit w) = (5 : ℝ)^w.length • product w (seed ℝ) := by
  induction w with
  | nil => simp [orbit,embed,seed,product]
  | cons a w ih =>
    rw [orbit,embed_step,ih,turn_scale,smul_smul,List.length_cons,pow_succ',product]
    rfl

def multiple (c : ℤ) (v : Triple ℤ) : Triple ℤ := (c*v.1,c*v.2.1,c*v.2.2)

theorem strictly_shorter {w z : List Bool} (h : w.length < z.length) :
    product w (seed ℝ) ≠ product z (seed ℝ) := by
  intro eq
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  have clear : orbit z = multiple (5*(5:ℤ)^k) (orbit w) := by
    apply embed_injective
    have mult (c : ℤ) (v : Triple ℤ) : embed (multiple c v) = (c : ℝ) • embed v := by
      simp [multiple,embed,Prod.smul_mk]
    rw [mult,denominator,denominator,eq,smul_smul,hk,pow_add,pow_succ]
    push_cast
    congr 1
    ring
  apply not_divisible z
  have five : (5 : Residue) = 0 := by decide
  rw [clear]
  simp [multiple,reduce,five]

theorem seed_free : Function.Injective (fun w => product w (seed ℝ)) := by
  intro w
  induction w with
  | nil =>
    rintro (_|⟨a,w⟩) h
    · rfl
    · exact (strictly_shorter (by simp : ([] : List Bool).length < (a::w).length) h).elim
  | cons a w ih =>
    rintro (_|⟨b,z⟩) h
    · exact (strictly_shorter (by simp : ([] : List Bool).length < (a::w).length) h.symm).elim
    have same : (a::w).length = (b::z).length :=
      le_antisymm (le_of_not_gt fun e => strictly_shorter e h.symm)
        (le_of_not_gt fun e => strictly_shorter e h)
    have ints : orbit (a::w) = orbit (b::z) := by
      apply embed_injective
      change product (a::w) (seed ℝ) = product (b::z) (seed ℝ) at h
      rw [denominator,denominator,same,h]
    have heads : a = b := by
      have e : a = false ↔ b = false := by
        rw [← first_symbol a w,← first_symbol b z,ints]
      cases a <;> cases b <;> simp_all only [Bool.true_eq_false,
        iff_false,iff_true,not_true_eq_false]
    subst b
    exact congrArg (List.cons a) (ih (turn_injective a h))

theorem free : Function.Injective product := fun _ _ h => seed_free (congrFun h _)

end MobiusOverlaps.Normal
