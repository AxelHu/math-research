module
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.Tactic.Ring

/-!
# Ideals and annihilators in arbitrary length
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Local
variable {R k I J : Type*} [CommRing R] [Field k] {n : ℕ}

/-- Data for a chain ring of length n+1. No coefficient section. -/
structure Data (R k : Type*) [CommRing R] [Field k] (n : ℕ) where
  π : R
  red : R →+* k
  onto : Function.Surjective red
  ker : ∀ x, red x = 0 ↔ π ∣ x
  nil : π ^ (n+1) = 0
  soc : ∀ x, π ^ n * x = 0 ↔ red x = 0

namespace Data

variable (D : Data R k n)

lemma unit {a : R} (h : D.red a ≠ 0) : IsUnit a := by
  obtain ⟨b,hb⟩ := D.onto (D.red a)⁻¹
  have hv : D.red (1-a*b) = 0 := by rw [map_sub,map_one,map_mul,hb,mul_inv_cancel₀ h,sub_self]
  have hn : IsNilpotent (1-a*b) := by
    obtain ⟨x,hx⟩ := (D.ker _).mp hv
    exact ⟨n+1,by rw [hx,mul_pow,D.nil,zero_mul]⟩
  apply isUnit_of_mul_isUnit_left (y := b)
  simpa only [sub_sub_cancel] using hn.isUnit_one_sub

lemma peel (x : R) (m : ℕ) : D.π ^ m ∣ x ∨
    ∃ i < m, ∃ u : R, IsUnit u ∧ x = D.π ^ i * u := by
  induction m generalizing x with
  | zero => exact Or.inl (by simp)
  | succ m ih =>
    by_cases h : D.red x = 0
    · obtain ⟨z,rfl⟩ := (D.ker _).mp h
      rcases ih z with ⟨y,rfl⟩ | ⟨i,hi,u,hu,rfl⟩
      · exact Or.inl ⟨y,by rw [pow_succ',mul_assoc]⟩
      · exact Or.inr ⟨i+1,Nat.succ_lt_succ hi,u,hu,by rw [pow_succ',mul_assoc]⟩
    · exact Or.inr ⟨0,Nat.succ_pos _,x,D.unit h,by simp⟩

lemma gen (A : Ideal R) :
    ∃ i ≤ n+1, D.π ^ i ∈ A ∧ ∀ x ∈ A, D.π ^ i ∣ x := by
  classical
  have h : ∃ i : ℕ, D.π ^ i ∈ A := ⟨n+1,by rw [D.nil]; exact A.zero_mem⟩
  let i := Nat.find h
  refine ⟨i,Nat.find_min' h (by rw [D.nil]; exact A.zero_mem),Nat.find_spec h,?_⟩
  intro x hx
  rcases D.peel x i with hdiv|⟨j,hj,u,hu,rfl⟩
  · exact hdiv
  · obtain ⟨b,hb⟩ := hu.exists_right_inv
    have hmem : D.π ^ j ∈ A := by
      simpa only [mul_assoc,hb,mul_one] using A.mul_mem_right b hx
    exact (not_lt.mpr (Nat.find_min' h hmem) hj).elim

lemma nil_threshold {i : ℕ} (hi : D.π ^ i = 0) : n < i := by
  by_contra! he
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le he
  have hpow := congrArg (fun m => D.π ^ m) hj
  have h0 := (D.soc 1).mp (by rw [mul_one,hpow,pow_add,hi,zero_mul])
  exact one_ne_zero ((map_one _).symm.trans h0)

lemma annihilator {i j : ℕ} (hij : i+j = n+1) (x : R) :
    D.π ^ i * x = 0 ↔ D.π ^ j ∣ x := by
  constructor
  · intro h
    rcases D.peel x j with hdiv|⟨l,hl,u,hu,rfl⟩
    · exact hdiv
    · rw [← mul_assoc,← pow_add] at h
      have hp := D.nil_threshold (i := i+l) (hu.mul_right_cancel (h.trans (zero_mul u).symm))
      omega
  · rintro ⟨y,rfl⟩
    rw [← mul_assoc,← pow_add,hij,D.nil,zero_mul]

end Data

end Local

end
end PhasePrices.ChainComparison
