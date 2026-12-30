module

public import PriceSpectrum.Expansion

/-! Indexing a mark multiset and regrouping the resulting weight array. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]
variable {n : ℕ}

omit [NeZero a] in
theorem enumerate_marks {M : Marks a} (h : size M = n) :
    ∃ r : Fin n → Fin a, M = ∑ t, mark (r t) 1 := by
  induction n generalizing M with
  | zero => exact ⟨Fin.elim0, by rw [eq_zero_of_size h]; simp⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ : ∃ i, 0 < M i := by
      by_contra! he
      have : M = 0 := funext fun i => Nat.eq_zero_of_le_zero (he i)
      simp [this] at h
    obtain ⟨T,rfl⟩ := peel hi
    rw [size_add,size_mark] at h
    obtain ⟨r,hr⟩ := ih (M:=T) (by omega)
    refine ⟨Fin.cons i r, ?_⟩
    simp [hr,Fin.sum_univ_succ,add_comm]

theorem value_sum {I : Type*} (M : I → Marks a) (s : Finset I) (i : Fin a) :
    value p (∑ t ∈ s, M t) i = ∑ t ∈ s, value p (M t) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih => rw [sum_insert ht,value_add,ih,sum_insert ht]

omit [NeZero a] in
theorem size_sum {I : Type*} (M : I → Marks a) (s : Finset I) :
    size (∑ t ∈ s, M t) = ∑ t ∈ s, size (M t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih => rw [sum_insert ht,size_add,ih,sum_insert ht]

def assigned (r : Fin n → Fin a) (u : Fin n → Fin (d+1)) (j : Fin (d+1)) :=
  ∑ t, if u t = j then mark (r t) 1 else (0 : Marks a)

omit [NeZero a] in
theorem assigned_total (r : Fin n → Fin a) (u : Fin n → Fin (d+1)) :
    ∑ j, assigned r u j = ∑ t, mark (r t) 1 := by
  simp only [assigned]
  rw [sum_comm]
  simp

theorem assigned_value (r : Fin n → Fin a) (u : Fin n → Fin (d+1)) (j : Fin (d+1)) :
    value p (assigned r u j) 0 = ∑ t, if u t = j then p^(r t).val else 0 := by
  rw [assigned,value_sum]
  exact sum_congr rfl fun t _ => by split <;> simp

theorem value_digits (r : Fin n → Fin a) :
    value p (∑ t, mark (r t) 1) 0 = ∑ t, p^(r t).val := by
  rw [value_sum]
  simp

theorem value_pos {M : Marks a} {i : Fin a} (h : 0 < value p M i) : 0 < size M := by
  by_contra! he
  rw [eq_zero_of_size (Nat.eq_zero_of_le_zero he), value_zero] at h
  omega

end PhasePrices.Spectrum
