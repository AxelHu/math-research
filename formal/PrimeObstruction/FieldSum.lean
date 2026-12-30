import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! # Finite-field and projective summation rules for the prime obstruction -/

namespace PrimeObstruction

open Finset

abbrev Point (p : ℕ) := ZMod p × ZMod p
abbrev Values (p : ℕ) := Point p → ZMod p
abbrev RowValues (p : ℕ) := Values p × Values p

variable {p : ℕ} [Fact p.Prime]

lemma cast_ne_zero {j : ℕ} (hj : j ∈ Ico 1 p) : (j : ZMod p) ≠ 0 := by
  have ⟨ha,hb⟩ := mem_Ico.mp hj
  intro e
  have h := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt hb, ZMod.val_zero] at h
  omega

lemma two_ne (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  simpa using (cast_ne_zero (p := p) (j := 2) (mem_Ico.mpr ⟨by decide, hp⟩))

lemma sum_low (j : ℕ) (hj : j < p - 1) : ∑ x : ZMod p, x ^ j = 0 :=
  FiniteField.sum_pow_lt_card_sub_one _ j (by rwa [ZMod.card])

lemma sum_top : ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  have hp := (Fact.out : p.Prime).one_lt
  calc
    _ = ∑ x : ZMod p, (1 - if x = 0 then 1 else 0 : ZMod p) := by
      refine sum_congr rfl fun x _ => ?_
      by_cases e : x = 0
      · simp [e, zero_pow (show p-1 ≠ 0 by omega)]
      · simp [e, ZMod.pow_card_sub_one_eq_one e]
    _ = _ := by simp [sum_sub_distrib, ZMod.card]

lemma sum_field_inv (hp : 2 < p) : ∑ x : ZMod p, x⁻¹ = 0 := by
  have h := Fintype.sum_equiv (Equiv.neg (ZMod p))
    (fun x => x⁻¹) (fun x => -x⁻¹) (by intro x; simp)
  rw [sum_neg_distrib] at h
  apply mul_left_cancel₀ (two_ne hp)
  rw [mul_zero, two_mul]
  exact eq_neg_iff_add_eq_zero.mp h

omit [Fact p.Prime] in
lemma mirror_sum (f : ℕ → ZMod p) :
    ∑ j ∈ Ico 1 p, f (p-j) = ∑ j ∈ Ico 1 p, f j := by
  refine sum_bij' (fun j _ => p-j) (fun j _ => p-j) ?_ ?_ ?_ ?_ ?_
  all_goals intro j hj; simp only [mem_Ico] at hj ⊢ <;> omega

lemma sum_range_inv (hp : 2 < p) : ∑ j ∈ Ico 1 p, (j : ZMod p)⁻¹ = 0 := by
  have h := mirror_sum (p := p) (fun j => (j : ZMod p)⁻¹)
  have e : ∀ j ∈ Ico 1 p, ((p-j : ℕ) : ZMod p)⁻¹ = -(j : ZMod p)⁻¹ := by
    intro j hj
    rw [Nat.cast_sub (mem_Ico.mp hj).2.le]
    simp
  rw [sum_congr rfl e, sum_neg_distrib] at h
  apply mul_left_cancel₀ (two_ne hp)
  rw [mul_zero, two_mul]
  exact eq_neg_iff_add_eq_zero.mp h.symm

/-- The projective representatives consist of (1,b) and the point (0,1). -/
def lineSum (f : Point p → ZMod p) : ZMod p :=
  (∑ b : ZMod p, f (1,b)) + f (0,1)

lemma lineSum_add (f g : Point p → ZMod p) :
    lineSum (fun w => f w + g w) = lineSum f + lineSum g := by
  simp only [lineSum, sum_add_distrib]
  ring

lemma lineSum_mul (c : ZMod p) (f : Point p → ZMod p) :
    lineSum (fun w => c * f w) = c * lineSum f := by
  simp [lineSum, ← mul_sum, mul_add]

lemma lineSum_mono (a b : ℕ) (h : a + b = p - 1) :
    lineSum (fun w : Point p => w.1 ^ a * w.2 ^ b) = 0 := by
  by_cases ha : a = 0
  · have hb : b = p - 1 := by omega
    simp [lineSum, ha, hb, sum_top]
  · have hb : b < p - 1 := by omega
    simp [lineSum, zero_pow ha, sum_low b hb]


/-- Homogeneous dependence on the direction. This inductive presentation
avoids choosing a polynomial representative of a function on a finite field. -/
inductive Weight (p : ℕ) [Fact p.Prime] : ℕ → (Point p → ZMod p) → Prop
  | zero (d : ℕ) : Weight p d (fun _ => 0)
  | const (c : ZMod p) : Weight p 0 (fun _ => c)
  | add {d f g} : Weight p d f → Weight p d g → Weight p d (fun w => f w + g w)
  | fst {d f} : Weight p d f → Weight p (d+1) (fun w => w.1 * f w)
  | snd {d f} : Weight p d f → Weight p (d+1) (fun w => w.2 * f w)

namespace Weight

variable {d e : ℕ} {f g : Point p → ZMod p}

lemma scale (h : Weight p d f) (c : ZMod p) :
    Weight p d (fun w => c * f w) := by
  induction h with
  | zero d => simpa using (Weight.zero (p := p) d)
  | const a => exact Weight.const _
  | add _ _ hf hg => simpa only [mul_add] using Weight.add hf hg
  | fst _ ih => simpa only [mul_left_comm c] using Weight.fst ih
  | snd _ ih => simpa only [mul_left_comm c] using Weight.snd ih

lemma sub (hf : Weight p d f) (hg : Weight p d g) :
    Weight p d (fun w => f w - g w) := by
  simpa [sub_eq_add_neg] using Weight.add hf (hg.scale (-1))

lemma mul (hf : Weight p d f) (hg : Weight p e g) :
    Weight p (d+e) (fun w => f w * g w) := by
  induction hf with
  | zero d => simpa using (Weight.zero (p := p) (d+e))
  | const c => simpa using hg.scale c
  | add _ _ h₁ h₂ => simpa only [add_mul] using Weight.add h₁ h₂
  | fst _ ih => simpa only [Nat.add_right_comm _ 1 e, mul_assoc] using Weight.fst ih
  | snd _ ih => simpa only [Nat.add_right_comm _ 1 e, mul_assoc] using Weight.snd ih

lemma projectiveAux (hf : Weight p d f) (a b : ℕ) (h : a+b+d = p-1) :
    lineSum (fun w => (w.1^a * w.2^b) * f w) = 0 := by
  induction hf generalizing a b with
  | zero d => simp [lineSum]
  | const c =>
    simpa only [mul_comm _ c, ← lineSum_mul, mul_zero] using
      congrArg (c * ·) (lineSum_mono (p := p) a b (by omega))
  | add _ _ h₁ h₂ =>
    simp only [mul_add, lineSum_add, h₁ a b h, h₂ a b h, add_zero]
  | fst _ ih =>
    convert ih (a+1) b (by omega) using 2
    funext w
    rw [pow_succ]
    ring
  | snd _ ih =>
    convert ih a (b+1) (by omega) using 2
    funext w
    rw [pow_succ]
    ring

lemma projective (hf : Weight p (p-1) f) : lineSum f = 0 := by
  simpa using hf.projectiveAux 0 0 (by omega)

end Weight

end PrimeObstruction
