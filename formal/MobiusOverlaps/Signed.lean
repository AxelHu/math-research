import MobiusOverlaps.Plane

/-! Signed exponent vectors for products of plane isometries.
The recurrence uses the orientation of the first letter to
conjugate the phase of the suffix. -/

noncomputable section
open scoped ComplexConjugate
namespace MobiusOverlaps.Small

variable {I : Type*}

def iter {X : Type*} (f : I → X → X) : List I → X → X
  | [] => id
  | i::w => f i ∘ iter f w

theorem line_products (f : I → Line) (w : List I) :
    ∃ b : Bool, ∀ x, iter (fun i => f i) w x = if b then -x else x := by
  induction w with
  | nil => exact ⟨false,fun _ => rfl⟩
  | cons a w ih =>
    obtain ⟨c,hc⟩ := line (f a)
    obtain ⟨d,hd⟩ := ih
    exact ⟨c ^^ d, fun x => by cases c <;> cases d <;> simp [iter,hc,hd]⟩

variable [Fintype I]

def phase (f : I → Plane) (e : I → ℤ) : ℂ := ∏ i, (f i 1) ^ e i

theorem phase_norm (f : I → Plane) (e : I → ℤ) : ‖phase f e‖ = 1 := by
  simp [phase,norm_prod,norm_zpow]

theorem phase_add (f : I → Plane) (e d : I → ℤ) :
    phase f (fun i => e i+d i) = phase f e * phase f d := by
  have hn (i : I) : f i 1 ≠ 0 := by simp
  simp only [phase,zpow_add₀ (hn _),Finset.prod_mul_distrib]

theorem phase_neg (f : I → Plane) (e : I → ℤ) :
    phase f (fun i => -e i) = conj (phase f e) := by
  rw [←Complex.inv_eq_conj (phase_norm f e)]
  simp only [phase,zpow_neg,Finset.prod_inv_distrib]

variable [DecidableEq I]

theorem phase_single (f : I → Plane) (a : I) :
    phase f (fun i => if a=i then 1 else 0) = f a 1 := by
  unfold phase
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ h
    simp only [if_neg (Ne.symm h),zpow_zero]
  · simp

def parity (b : I → Bool) : List I → Bool
  | [] => false
  | a::w => b a ^^ parity b w

def powers (b : I → Bool) : List I → I → ℤ
  | [], _ => 0
  | a::w, i => (if a=i then 1 else 0) + (if b a then -(powers b w i) else powers b w i)

omit [Fintype I] in
theorem powers_bounds (b : I → Bool) (w : List I) (i : I) :
    -(w.length : ℤ) ≤ powers b w i ∧ powers b w i ≤ w.length := by
  induction w with
  | nil => simp [powers]
  | cons a w ih =>
    rw [powers,List.length_cons]
    split_ifs <;> omega

theorem plane_products (f : I → Plane) (b : I → Bool)
    (hb : ∀ i z, f i z = f i 1 * conjugate (b i) z) (w : List I) (z : ℂ) :
    iter (fun i => f i) w z = phase f (powers b w) * conjugate (parity b w) z := by
  induction w with
  | nil => simp [iter,powers,phase,conjugate,parity]
  | cons a w ih =>
    rw [iter,Function.comp_apply,ih,hb,parity]
    have e : powers b (a::w) = fun i => (if a=i then 1 else 0)
          + (if b a then -powers b w i else powers b w i) := by
      funext i
      rw [powers]
    rw [e,phase_add,phase_single]
    cases h : b a <;> cases h' : parity b w <;>
      simp [conjugate,phase_neg,mul_assoc]

end MobiusOverlaps.Small
