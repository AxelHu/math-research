module
public import CommutingLifts.ModularDefectSchur
public import CommutingLifts.ModularDefectConcentrate

/-!
# Schur extraction commutes with column compression and summation of the local inequalities
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants

namespace Board

variable {n m : ℕ}


open Polynomial

variable (d : ℕ → ℕ) {J : ℕ} (lam : Fin m → ℕ)

theorem compressed_words (hj : J+1 < n) (u : Fin n → Fin m) :
    (stage n d J).words u - (partialColumn n d (J+1) 0).words u =
    bracket (d (J+1)) *
      ((partialColumn n d (J+1) 1).words u - (partialColumn n d (J+1) 0).words u) := by
  unfold words weights deg
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro w _
  rw [compress_word d hj,add_sub_cancel_left]

theorem compressed_schur (hj : J+1 < n) :
    (stage n d J).schur lam - (partialColumn n d (J+1) 0).schur lam =
    bracket (d (J+1)) *
      ((partialColumn n d (J+1) 1).schur lam - (partialColumn n d (J+1) 0).schur lam) := by
  unfold schur
  rw [← subtract,← subtract,← scalar]
  simp_rw [compressed_words d hj]

theorem zero_pos : Alternant.Positive 2 0 :=
  ⟨0,by simp⟩

theorem sum_pos {p q : ℤ[X]} (hp : Alternant.Positive 2 p) (hq : Alternant.Positive 2 q) :
    Alternant.Positive 2 (p+q) := by
  obtain ⟨P,rfl⟩ := hp
  obtain ⟨Q,rfl⟩ := hq
  exact ⟨P+Q,by rw [Polynomial.map_add,mul_add]⟩

theorem shift_pos {p : ℤ[X]} (hp : Alternant.Positive 2 p) :
    Alternant.Positive 2 (X*p) := by
  obtain ⟨P,rfl⟩ := hp
  exact ⟨X*P,by rw [Polynomial.map_mul,Polynomial.map_X,mul_left_comm]⟩

variable (F : ℕ → ℤ[X])

def second (t : ℕ) := (1+X) * F (t+1) - X * F t - F (t+2)

def gap (t : ℕ) := X^t * (F 1 - F 0) - (F (t+1) - F t)

theorem gap_rec (t : ℕ) : gap F (t+1) = X * gap F t + second F t := by
  unfold gap second
  rw [pow_succ]
  ring

def errorAt (r : ℕ) := bracket r * (F 1 - F 0) - (F r - F 0)

theorem error_rec (r : ℕ) : errorAt F (r+1) = errorAt F r + gap F r := by
  unfold errorAt gap
  rw [bracket_rec]
  ring

variable {F} {r : ℕ}

theorem gap_pos (h : ∀ t, t+1 ≤ r → Alternant.Positive 2 (second F t)) :
    Alternant.Positive 2 (gap F r) := by
  induction r with
  | zero => simpa [gap] using zero_pos
  | succ r ih =>
    rw [gap_rec]
    exact sum_pos (shift_pos (ih fun t ht => h t (by omega))) (h r le_rfl)

theorem error_pos (h : ∀ t, t+2 ≤ r → Alternant.Positive 2 (second F t)) :
    Alternant.Positive 2 (errorAt F r) := by
  induction r with
  | zero => simpa [errorAt,bracket] using zero_pos
  | succ r ih =>
    rw [error_rec]
    exact sum_pos (ih fun t ht => h t (by omega)) (gap_pos fun t ht => h t (by omega))

end Board

end ModularDefect

end
end CommutingLifts
