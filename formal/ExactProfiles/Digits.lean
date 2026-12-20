import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Fixed-length rational affine digit words, in outermost-first order. -/
namespace ExactProfiles.Digits

/-- The numerator on the denominator-`B^n` grid. -/
def N (A B : ℕ) {n : ℕ} (w : Fin n → Fin B) : ℕ :=
  ∑ i : Fin n, A ^ i.val * B ^ (n - 1 - i.val) * (w i).val

/-- Appending the innermost digit multiplies the prefix numerator by `B`. -/
theorem N_succ (A B : ℕ) {n : ℕ} (w : Fin (n + 1) → Fin B) :
    N A B w = B * N A B (fun i : Fin n => w i.castSucc)
      + A ^ n * (w (Fin.last n)).val := by
  unfold N
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.add_one_sub_one, Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : n - i.val = (n - 1 - i.val) + 1 := by have := i.isLt; omega
  rw [he, pow_succ]
  ring

/-- All digits, including the last, are determined by the numerator at fixed length. -/
theorem N_injective {A B : ℕ} (hc : A.Coprime B) (hB : 2 ≤ B) (n : ℕ) :
    Function.Injective (N A B (n := n)) := by
  induction n with
  | zero => intro u v _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro u v h
    rw [N_succ, N_succ] at h
    have hm : A ^ n * (u (Fin.last n)).val ≡ A ^ n * (v (Fin.last n)).val [MOD B] := by
      have hh := congrArg (fun a => a % B) h
      simpa [Nat.ModEq, Nat.add_mod] using hh
    have hd : u (Fin.last n) = v (Fin.last n) := by
      apply Fin.ext
      exact (hm.cancel_left_of_coprime (hc.symm.pow_right n)).eq_of_lt_of_lt
        (u (Fin.last n)).isLt (v (Fin.last n)).isLt
    rw [hd] at h
    have hp : (fun i : Fin n => u i.castSucc) = (fun i : Fin n => v i.castSucc) :=
      ih (Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (Nat.add_right_cancel h))
    funext i
    exact Fin.lastCases hd (fun k => congrFun hp k) i

/-- The single-digit map, over the reals. -/
noncomputable def step (A B : ℕ) (j : Fin B) (x : ℝ) : ℝ := ((A : ℝ) * x + j.val) / B

/-- Add the last (innermost) map on the right: digit zero is outermost. -/
noncomputable def compose (A B : ℕ) : {n : ℕ} → (Fin n → Fin B) → ℝ → ℝ
  | 0, _, x => x
  | n+1, w, x => compose A B (n := n) (fun i => w i.castSucc) (step A B (w (Fin.last n)) x)

/-- The full affine action, not just at the origin. -/
theorem compose_eq {A B : ℕ} (hB : 2 ≤ B) {n : ℕ} (w : Fin n → Fin B) (x : ℝ) :
    compose A B w x = ((A : ℝ) ^ n * x + (N A B w : ℝ)) / (B : ℝ) ^ n := by
  induction n generalizing x with
  | zero => simp [compose, N]
  | succ n ih =>
    rw [compose, ih, N_succ]
    simp only [step, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ]
    have hn : B ≠ 0 := by omega
    have hb : (B : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
    ring

/-- The real translation is the value of the affine composition at zero. -/
theorem translation_eq {A B : ℕ} (hB : 2 ≤ B) {n : ℕ} (w : Fin n → Fin B) :
    compose A B w 0 = (N A B w : ℝ) / (B : ℝ) ^ n := by simp [compose_eq hB]

/-- Integer floor, for offsets of either sign: all grid indices undergo the same shift. -/
theorem floor_eq {A B : ℕ} (hB : 2 ≤ B) {n : ℕ} (w : Fin n → Fin B) (t : ℝ) :
    ⌊(B : ℝ) ^ n * ((N A B w : ℝ) / (B : ℝ) ^ n + t)⌋ =
      (N A B w : ℤ) + ⌊(B : ℝ) ^ n * t⌋ := by
  have hn : B ≠ 0 := by omega
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [mul_add, mul_comm _ ((N A B w : ℝ) / _), div_mul_cancel₀ _ (pow_ne_zero n hb), Int.floor_natCast_add]

theorem floor_injective {A B : ℕ} (hc : A.Coprime B) (hB : 2 ≤ B) (n : ℕ) (t : ℝ) :
    Function.Injective (fun w : Fin n → Fin B =>
      ⌊(B : ℝ) ^ n * ((N A B w : ℝ) / (B : ℝ) ^ n + t)⌋) := by
  intro u v h
  simp only [floor_eq hB, add_left_inj, Nat.cast_inj] at h
  exact N_injective hc hB n h

/-- Restricting to any family of admissible words (for instance, a fixed mask) is allowed. -/
theorem floor_injOn {A B : ℕ} (hc : A.Coprime B) (hB : 2 ≤ B) (n : ℕ) (t : ℝ)
    (S : Set (Fin n → Fin B)) :
    Set.InjOn (fun w : Fin n → Fin B =>
      ⌊(B : ℝ) ^ n * ((N A B w : ℝ) / (B : ℝ) ^ n + t)⌋) S :=
  (floor_injective hc hB n t).injOn

theorem low_floor_injOn {B : ℕ} (hB : 2 ≤ B) (n : ℕ) (t : ℝ) (S : Set (Fin n → Fin B)) :
    Set.InjOn (fun w : Fin n → Fin B =>
      ⌊(B : ℝ) ^ n * ((N 1 B w : ℝ) / (B : ℝ) ^ n + t)⌋) S :=
  floor_injOn (Nat.coprime_one_left _) hB n t S

end ExactProfiles.Digits
