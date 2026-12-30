module

public import PriceSpectrum.Above

/-! A refinement can be partitioned over any prescribed decomposition of its roots. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]
variable {M N R S : Marks a}

omit [NeZero a] in
theorem split_entry {T : Marks a} {i : Fin a}
    (h : T + mark i 1 = R + S) :
    (∃ W, R = W + mark i 1 ∧ T = W + S) ∨
    (∃ W, S = W + mark i 1 ∧ T = R + W) := by
  have hi := congrFun h i
  simp only [Pi.add_apply, mark_self] at hi
  by_cases hR : 1 ≤ R i
  · obtain ⟨W,rfl⟩ := peel hR
    exact Or.inl ⟨W,rfl,add_right_cancel (h.trans (add_right_comm _ _ _))⟩
  · obtain ⟨W,rfl⟩ := peel (by omega : 1 ≤ S i)
    exact Or.inr ⟨W,rfl,add_right_cancel (h.trans (add_assoc _ _ _).symm)⟩

theorem Above.parts {M : Marks a} (h : Above p M (N+R)) (hp : 1 < p) :
    ∃ A B, M = A + B ∧ Above p A N ∧ Above p B R := by
  by_cases he : M = N+R
  · exact ⟨N,R,he,.refl ..,.refl ..⟩
  obtain ⟨i,T,ht,hr⟩ := h.reduce hp he
  have hsize : size (T + mark i 1) < size M := by rw [ht]; simp [hp]
  obtain ⟨A,B,hAB,hA,hB⟩ := hr.parts hp
  rcases split_entry hAB with ⟨W,rfl,rfl⟩ | ⟨W,rfl,rfl⟩
  · exact ⟨_,B,ht.trans (add_right_comm _ _ _),
      ((Above.refl _ _).add (above_split hp i)).trans hA,hB⟩
  · exact ⟨A,_,ht.trans (add_assoc _ _ _),hA,
      ((Above.refl _ _).add (above_split hp i)).trans hB⟩
termination_by size M
decreasing_by exact hsize

theorem Above.sum_parts {ι : Type*} (s : Finset ι) (B : ι → Marks a)
    (h : Above p M (∑ i ∈ s, B i)) (hp : 1 < p) :
    ∃ A : ι → Marks a, M = ∑ i ∈ s, A i ∧ ∀ i ∈ s, Above p (A i) (B i) := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty =>
    rw [sum_empty] at h
    exact ⟨fun _ => 0,by rw [sum_empty]; exact eq_zero_of_size (h.empty size_zero),by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    obtain ⟨X,Y,hxy,hx,hy⟩ := h.parts hp
    obtain ⟨A,rfl,ha⟩ := ih hy
    refine ⟨Function.update A i X, ?_, ?_⟩
    · rw [sum_insert hi, Function.update_self,hxy]
      congr 1
      exact sum_congr rfl fun j hj => (Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _).symm
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using hx
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact ha _ hj

end PhasePrices.Spectrum
