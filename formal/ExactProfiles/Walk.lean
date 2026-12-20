import ExactProfiles.Digits

/-! Mixed digit words along all nonnegative walks. Every high step
introduces one free digit. Low digits are already specified in the walk.
The two indices are the high count and the final height. -/

noncomputable section
namespace ExactProfiles

inductive Walk (A : ℕ) : ℕ → ℕ → Type
  | empty : Walk A 0 0
  | high {n e : ℕ} (p : Walk A n e) : Walk A (n+1) (e+1)
  | low {n e : ℕ} (p : Walk A n (e+1)) (digit : Fin A) : Walk A n e

namespace Walk

variable {A B n e : ℕ}

/-- Append the new map innermost, preserving the order in the spelling. -/
def applyWord : {n e : ℕ} → Walk A n e → (Fin n → Fin B) → ℝ → ℝ
  | _, _, empty, _, y => y
  | _, _, high p, w, y =>
    applyWord p (fun i => w i.castSucc) (Digits.step A B (w (Fin.last _)) y)
  | _, _, low p i, w, y => applyWord p w (Digits.step 1 A i y)

def num : {n e : ℕ} → Walk A n e → (Fin n → Fin B) → ℕ
  | _, _, empty, _ => 0
  | _, _, @high _ _ e p, w =>
    B * num p (fun i => w i.castSucc) + A ^ e * (w (Fin.last _)).val
  | _, _, @low _ _ e p i, w => num p w + A ^ e * i.val

/-- The denominator remains a power of B despite every inserted low step. -/
theorem applyWord_eq (hA : 2 ≤ A) (hB : 2 ≤ B) (p : Walk A n e)
    (w : Fin n → Fin B) (y : ℝ) :
    applyWord p w y = ((A : ℝ) ^ e * y + (num p w : ℝ)) / (B : ℝ) ^ n := by
  have ha : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  induction p generalizing y with
  | empty => simp [applyWord, num]
  | high p ih =>
    rw [applyWord, ih, num]
    simp only [Digits.step, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
    ring
  | low p i ih =>
    rw [applyWord, ih, num]
    simp only [Digits.step, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
    ring

theorem num_injective (hc : A.Coprime B) (hB : 2 ≤ B) (p : Walk A n e) :
    Function.Injective (fun w : Fin n → Fin B => num p w) := by
  induction p with
  | empty => intro u v _; exact Subsingleton.elim _ _
  | low p i ih =>
    intro u v h
    simp only [num] at h
    exact ih (Nat.add_right_cancel h)
  | @high n e p ih =>
    intro u v h
    simp only [num] at h
    have hm : A ^ e * (u (Fin.last n)).val ≡ A ^ e * (v (Fin.last n)).val [MOD B] := by
      simpa [Nat.ModEq, Nat.add_mod] using congrArg (fun a => a % B) h
    have hd : u (Fin.last n) = v (Fin.last n) := by
      apply Fin.ext
      exact (hm.cancel_left_of_coprime (hc.symm.pow_right e)).eq_of_lt_of_lt
        (u (Fin.last n)).isLt (v (Fin.last n)).isLt
    rw [hd] at h
    have hp := ih (Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (Nat.add_right_cancel h))
    funext i
    exact Fin.lastCases hd (fun k => congrFun hp k) i

/-- Resolution B^n reads every high digit, for every real continuation
and arbitrary translation of the observation grid. -/
theorem grid_injective (hc : A.Coprime B) (hA : 2 ≤ A) (hB : 2 ≤ B) (p : Walk A n e)
    (y t : ℝ) :
    Function.Injective (fun w : Fin n → Fin B =>
      ⌊(B : ℝ) ^ n * (applyWord p w y + t)⌋) := by
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have h (w : Fin n → Fin B) :
      ⌊(B : ℝ) ^ n * (applyWord p w y + t)⌋ =
       (num p w : ℤ) + ⌊(A : ℝ) ^ e * y + (B : ℝ) ^ n * t⌋ := by
    rw [applyWord_eq hA hB, mul_add, mul_comm _ (_ / _),
      div_mul_cancel₀ _ (pow_ne_zero n hb), add_comm _ (num p w : ℝ), add_assoc,
      Int.floor_natCast_add]
  intro w v hgrid
  simp only [h, add_left_inj, Nat.cast_inj] at hgrid
  exact num_injective hc hB p hgrid

theorem word_injective (hc : A.Coprime B) (hA : 2 ≤ A) (hB : 2 ≤ B) (p : Walk A n e)
    (y : ℝ) : Function.Injective (fun w : Fin n → Fin B => applyWord p w y) := by
  intro w v h
  exact grid_injective hc hA hB p y 0
    (congrArg (fun a : ℝ => ⌊(B : ℝ) ^ n * (a + 0)⌋) h)

end Walk
end ExactProfiles
