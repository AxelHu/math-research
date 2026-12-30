module

public import PriceSpectrum.Windows

/-! The exact maximum of a smallest rotation, with arbitrary multiplicities. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]

def weighed (p : ℕ) (M : Fin a → ℕ) (n : ℕ) := ∑ k ∈ range n, p^k * M (↑k)

def value (p : ℕ) (M : Fin a → ℕ) (i : Fin a) := weighed p (rotate M i) a

def upper (p a d : ℕ) [NeZero a] := weighed p (evenMarks a d) a

theorem by_parts (hp : 1 ≤ p) (M N : Fin a → ℕ)
    (h : ∀ t, pref M t ≤ pref N t) (t : ℕ) :
    weighed p N t + p^t * pref M t ≤ weighed p M t + p^t * pref N t := by
  induction t with
  | zero => simp [weighed,pref]
  | succ t ih =>
    have w : p^t ≤ p^(t+1) := Nat.pow_le_pow_right hp (Nat.le_succ t)
    have z := Nat.mul_le_mul_left (p^(t+1)-p^t) (h (t+1))
    rw [Nat.sub_mul,Nat.sub_mul] at z
    have hM := Nat.mul_le_mul_right (pref M (t+1)) w
    have hN := Nat.mul_le_mul_right (pref N (t+1)) w
    simp only [weighed, pref, sum_range_succ, mul_add] at hM hN ih z ⊢
    omega

theorem weighed_le (hp : 1 ≤ p) (M N : Fin a → ℕ)
    (h : ∀ t, pref M t ≤ pref N t) (hs : size M = size N) :
    weighed p N a ≤ weighed p M a := by
  have t := by_parts hp M N h a
  rw [pref_full,pref_full,hs] at t
  exact Nat.le_of_add_le_add_right t

theorem even_value (hp : 1 ≤ p) (i : Fin a) :
    upper p a d ≤ value p (evenMarks a d) i := by
  exact weighed_le hp _ _
    (fun t => by rw [pref_even]; exact even_bound i t) (by simp)

theorem small_rotation (hp : 1 ≤ p) (M : Fin a → ℕ) :
    ∃ i, value p M i ≤ upper p a (size M) := by
  obtain ⟨i,hi⟩ := cyclic_min M
  refine ⟨i,weighed_le hp _ _ (fun t => ?_) (by simp)⟩
  rw [pref_even]
  exact hi t

theorem exact_bound (hp : 1 ≤ p) :
    IsGreatest {b : ℕ | ∃ M : Fin a → ℕ, size M = d ∧ ∀ i, b ≤ value p M i}
      (upper p a d) := by
  refine ⟨⟨_,size_even,even_value hp⟩,?_⟩
  rintro b ⟨M,rfl,hM⟩
  obtain ⟨i,h⟩ := small_rotation hp M
  exact le_trans (hM i) h

end PhasePrices.Spectrum
