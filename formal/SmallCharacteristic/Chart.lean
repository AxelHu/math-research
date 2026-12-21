import SmallCharacteristic.Numerator

/-! Structure of a finite chart once the two residue classes are chosen. -/

open Polynomial Matrix

namespace SmallCharacteristic.Inverse

variable {K : Type*} [Field K] [Infinite K] {p a s l : ℕ}

structure Chart (K : Type*) [Field K] (s l : ℕ) where
  M : Mat K
  v : Vec K
  nonzero : M.det ≠ 0
  coprime : IsCoprime (v 0) (v 1)
  degree : max (v 0).natDegree (v 1).natDegree = 1 + s * l
  bounded : Bounded M l
  residues : ∀ i, ∃ a b : K[X], v i = a ^ s + b ^ s * X
  image : ∀ i, ∃ c : K[X], (M *ᵥ v) i = c ^ s

/-- This statement is local to a chosen coordinate chart. The geometric
argument separately transports it to a chart about each point. -/
theorem Chart.gap [ExpChar K p] (hs : s = p ^ a) (hs3 : 3 ≤ s)
    (F : Chart K s l) (i k : Fin 2) (j : ℕ) (hj : 2 ≤ j) (hjs : j < s) :
    hasseDeriv j (F.M.det ^ (s - 1) * F.M.adjugate i k) = 0 := by
  have hv (r : Fin 2) (n : ℕ) (hn : 2 ≤ n) (hns : n < s) :
      hasseDeriv n (F.v r) = 0 := by
    obtain ⟨A, B, he⟩ := F.residues r
    rw [he, map_add, Sparse.power_zero hs _ (by omega) hns,
      Sparse.power_factor hs _ _ hns, hasseDeriv_X _ hn, mul_zero, add_zero]
  have heq (r : Fin 2) (n : ℕ) (hn : 1 ≤ n) (hns : n < s) :
      hasseDeriv n ((F.M *ᵥ F.v) r) = 0 := by
    obtain ⟨A, he⟩ := F.image r
    rw [he, Sparse.power_zero hs _ hn hns]
  have hdeg : l + l + l < max (F.v 0).natDegree (F.v 1).natDegree := by
    rw [F.degree]
    linarith only [Nat.mul_le_mul_right l hs3]
  have h := numerator_gap hs F.nonzero F.coprime hdeg F.bounded hv heq hj hjs
  exact congrArg (fun N : Mat K => N i k) h

theorem Chart.order_at_zero [ExpChar K p] (hs : s = p ^ a) (hs3 : 3 ≤ s)
    (F : Chart K s l) {m : ℕ} {E : K[X]} (hd : F.M.det = X ^ m * E)
    (he : E.coeff 0 ≠ 0)
    (hrank : ∃ i k : Fin 2, (F.M.adjugate i k).coeff 0 ≠ 0) :
    m % s = 0 ∨ m % s = s - 1 := by
  obtain ⟨i, k, h⟩ := hrank
  exact Sparse.local_multiplicity hs (by omega) hd he h (F.gap hs hs3 i k)

/-- Every positive determinant multiplicity with the stated residue
restriction is at least s-1. -/
theorem multiplicity_lower {m : ℕ} (hs : 3 ≤ s) (hm : 0 < m)
    (hc : m % s = 0 ∨ m % s = s - 1) : s - 1 ≤ m := by
  by_cases h : m < s
  · rw [Nat.mod_eq_of_lt h] at hc
    omega
  · omega

/-- The cubic case admits exactly two zeros, each of order s-1. -/
theorem cubic_divisor {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hs : 3 ≤ s) (hm : ∀ i, 0 < m i)
    (hc : ∀ i, m i % s = 0 ∨ m i % s = s - 1)
    (htotal : ∑ i, m i = 2 * (s - 1)) :
    Fintype.card ι = 2 ∧ ∀ i, m i = s - 1 := by
  classical
  have hl (i : ι) := multiplicity_lower hs (hm i) (hc i)
  have hbound : Fintype.card ι * (s - 1) ≤ 2 * (s - 1) := by
    simpa [htotal] using (Finset.sum_le_sum
      (s := Finset.univ) (f := fun _ => s - 1) (g := m) (fun i _ => hl i))
  have hle : Fintype.card ι ≤ 2 :=
    Nat.le_of_mul_le_mul_right hbound (by omega)
  have hcard : Fintype.card ι = 2 := by
    by_contra! h
    have hn : Nonempty ι := by
      by_contra! he
      haveI := he
      simp at htotal
      omega
    obtain ⟨i⟩ := hn
    have heq : ∀ j : ι, i = j := by
      intro j
      have := Fintype.card_le_one_iff.mp (show Fintype.card ι ≤ 1 by omega)
      exact this i j
    have hv : m i = 2 * (s - 1) := by
      rw [Finset.sum_eq_single i] at htotal
      · exact htotal
      · exact fun j _ hne => (hne (heq j).symm).elim
      · simp
    have hg := hc i
    rw [hv, show 2 * (s - 1) = s - 2 + s by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show s - 2 < s by omega)] at hg
    omega
  refine ⟨hcard, fun i => ?_⟩
  by_contra! hne
  have hstrict := Finset.sum_lt_sum
    (s := Finset.univ) (f := fun _ => s - 1) (g := m)
    (fun j _ => hl j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hl i) (Ne.symm hne)⟩
  simp [hcard, htotal] at hstrict

end SmallCharacteristic.Inverse
