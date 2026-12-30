module

public import PriceSpectrum.Frontier

/-! Expand to a prescribed length while preserving a chosen rotation. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]
variable {n : ℕ}

theorem full_turn (hp : 1 < p) (M : Marks a) :
    (p-1) * (∑ i, value p M i) = (p^a-1) * size M := by
  have h := sum_congr (s₁:=univ) rfl fun i _ => value_succ hp M i
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h
  have hs : (∑ i, value p M (i+1)) = ∑ i, value p M i :=
    Equiv.sum_comp (Equiv.addRight 1) (value p M)
  rw [hs] at h
  unfold size
  rw [Nat.sub_mul,one_mul]
  omega

theorem mass_compare (hp : 1 < p) {M N : Marks a}
    (h : ∀ i, value p M i ≤ value p N i) : size M ≤ size N := by
  apply Nat.le_of_mul_le_mul_left _ (by have := power_pos hp a;omega : 0 < p^a-1)
  rw [← full_turn hp,← full_turn hp]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun i _ => h i)

theorem outside (M : Marks a) (i : Fin a) (h : size M < value p M i) :
    ∃ j, i ≠ j ∧ 0 < M j := by
  by_contra! hc
  have hz (j : Fin a) (e : j ≠ i) : M j = 0 := Nat.eq_zero_of_le_zero (hc j e.symm)
  have he : M = mark i (M i) := by
    funext j
    by_cases e : j = i
    · simp [e,mark]
    · simp [hz j e,mark,e]
  rw [he] at h
  simp at h

theorem at_length (hp : 1 < p) (M : Marks a) (i : Fin a)
    (hl : size M ≤ n) (hm : size M ≡ n [MOD p-1]) (hu : n ≤ value p M i) :
    ∃ N, size N = n ∧ Same p M N ∧ value p N i = value p M i := by
  rcases hl.eq_or_lt with he|hs
  · exact ⟨M,he,Nat.ModEq.refl _,rfl⟩
  obtain ⟨j,hij,hj⟩ := outside M i (lt_of_lt_of_le hs hu)
  obtain ⟨T,rfl⟩ := peel hj
  have hd : size (T + mark (j-1) p) = size (T + mark j 1) + (p-1) := by
    simp only [size_add,size_mark]
    omega
  have hv : value p (T + mark (j-1) p) i = value p (T + mark j 1) i := by
    rw [value_add,split_mark hp,mark,ite_eq_right hij,add_zero,← value_add]
  have hm' : size (T + mark (j-1) p) ≡ n [MOD p-1] := by
    rw [hd]
    simpa [Nat.ModEq] using hm
  obtain ⟨N,hn,ht,hv'⟩ := at_length hp (T + mark (j-1) p) i
    (hd.le.trans (step_gap hm hs)) hm' (hu.trans hv.ge)
  exact ⟨N,hn,(split_same hp T j).trans ht,hv'.trans hv⟩
termination_by n - size M
decreasing_by subst_vars; simp only [size_add,size_mark] at *; omega

end PhasePrices.Spectrum
