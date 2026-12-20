import FiniteHeightDeficit.Slots
import Mathlib.Tactic.ByContra

/-! Lift the integer certificate to arbitrary real ratios in the windows. -/

noncomputable section
namespace FiniteHeightDeficit.Six

def inWindows (r : Fin 6 → ℝ) : Prop :=
  ∀ i, (loNum i : ℝ) / loDen i < r i ∧ r i < (hiNum i : ℝ) / hiDen i

theorem real_positive (i : Fin 6) :
    (0:ℝ) < loNum i ∧ (0:ℝ) < loDen i ∧ (0:ℝ) < hiNum i ∧ (0:ℝ) < hiDen i := by
  exact_mod_cast positive i

variable {r : Fin 6 → ℝ}

theorem inWindows.pos (hr : inWindows r) (i : Fin 6) : 0 < r i :=
  (div_pos (real_positive i).1 (real_positive i).2.1).trans (hr i).1

theorem inWindows.mono (hr : inWindows r) : StrictMono r := by
  intro i j hij
  refine (hr i).2.trans (lt_trans ?_ (hr j).1)
  rw [div_lt_div_iff₀ (real_positive i).2.2.2 (real_positive j).2.1]
  exact_mod_cast ordered i j hij

def quotient (r : Fin 6 → ℝ) (t : Fin 15) : ℝ :=
  r (slot t).2 / r (slot t).1

private theorem fraction (a b c d : ℝ) : a*d/(b*c) = (a/b)/(c/d) := by
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ac_rfl

theorem inWindows.range (hr : inWindows r) (t : Fin 15) :
    (lowerNum t : ℝ) / lowerDen t < quotient r t ∧
      quotient r t < (upperNum t : ℝ) / upperDen t := by
  let i := (slot t).1
  let j := (slot t).2
  have lo := div_pos (real_positive j).1 (real_positive j).2.1
  have hi := div_pos (real_positive i).1 (real_positive i).2.1
  simp only [lowerNum,lowerDen,upperNum,upperDen, Nat.cast_mul,fraction,quotient]
  constructor
  · exact (div_lt_div_of_pos_left lo (hr.pos i) (hr i).2).trans
      (div_lt_div_of_pos_right (hr j).1 (hr.pos i))
  · exact (div_lt_div_of_pos_left (hr.pos j) hi (hr i).1).trans
      (div_lt_div_of_pos_right (hr j).2 hi)

theorem inWindows.separate (hr : inWindows r) {s t : Fin 15}
    (h : s.val + 2 ≤ t.val) : quotient r s < quotient r t := by
  refine (hr.range s).2.trans (lt_trans ?_ (hr.range t).1)
  have hs : 0 < (upperDen s : ℝ) := by
    rw [upperDen, Nat.cast_mul]
    exact mul_pos (real_positive _).2.2.2 (real_positive _).1
  have ht : 0 < (lowerDen t : ℝ) := by
    rw [lowerDen,Nat.cast_mul]
    exact mul_pos (real_positive _).2.1 (real_positive _).2.2.1
  rw [div_lt_div_iff₀ hs ht]
  exact_mod_cast separated s t h

theorem no_three (hr : inWindows r) (f : Fin 3 → Fin 15) (hf : Function.Injective f)
    (x : ℝ) (h : ∀ j, quotient r (f j) = x) : False := by
  have hd (i j : Fin 3) : (f i).val + 2 > (f j).val := by
    by_contra! hz
    have hh := hr.separate hz
    rw [h i,h j] at hh
    exact hh.false
  have h₀₁ : f 0 ≠ f 1 := hf.ne (by decide)
  have h₀₂ : f 0 ≠ f 2 := hf.ne (by decide)
  have h₁₂ : f 1 ≠ f 2 := hf.ne (by decide)
  have h1 := hd 0 1
  have h2 := hd 0 2
  have h3 := hd 1 2
  have h4 := hd 1 0
  have h5 := hd 2 0
  have h6 := hd 2 1
  omega

end FiniteHeightDeficit.Six
