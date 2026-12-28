module
public import CommutingLifts.CommonGraphsSupport

/-!
# Permutation invariance of graph scores and blockwise order invariance of word sums
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

variable {n : ℕ}

def edgeValue (E : Fin n → Fin n → ℕ) (i j : Fin n) := E (min i j) (max i j)

theorem edge_symm (E : Fin n → Fin n → ℕ) (i j : Fin n) :
    edgeValue E i j = edgeValue E j i := by
  rw [edgeValue,edgeValue,min_comm,max_comm]

theorem edge_of_lt (E : Fin n → Fin n → ℕ) {i j : Fin n} (h : i < j) :
    edgeValue E i j = E i j := by
  rw [edgeValue,min_eq_left h.le,max_eq_right h.le]

theorem twice_internal (c : Labels n) (E : Fin n → Fin n → ℕ) :
    internal c E + internal c E =
      ∑ i, ∑ j, if i ≠ j ∧ c i = c j then edgeValue E i j else 0 := by
  unfold internal
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|rfl|h
  · simp [edge_of_lt E h,h,h.ne,h.asymm]
  · simp
  rw [edge_symm,edge_of_lt E h]
  simp [h,h.ne.symm,h.asymm,eq_comm]

def rename (σ : Perm (Fin n)) (c : Labels n) : Labels n := c ∘ σ.symm

theorem internal_rename (c : Labels n) (E : Fin n → Fin n → ℕ) (σ : Perm (Fin n)) :
    internal (rename σ c) E =
      internal c (fun i j => edgeValue E (σ i) (σ j)) := by
  suffices h : internal (rename σ c) E + internal (rename σ c) E =
      internal c (fun i j => edgeValue E (σ i) (σ j)) +
        internal c (fun i j => edgeValue E (σ i) (σ j)) by omega
  rw [twice_internal,twice_internal,← Equiv.sum_comp σ]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun j _ => ?_
  simp only [rename,Function.comp_apply,Equiv.symm_apply_apply,ne_eq,Equiv.apply_eq_iff_eq]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [edge_of_lt _ h]
  · simp
  rw [edge_symm _ i j,edge_of_lt _ h,edge_symm E]

def OrderedWithin (c : Labels n) (σ : Perm (Fin n)) : Prop :=
  ∀ i j, i < j → c i = c j → σ i < σ j

theorem ones_perm (w : Binary n) (σ : Perm (Fin n)) :
    ones (w ∘ σ) = ones w := Equiv.sum_comp σ (fun i => (w i).val)

theorem inv_transport (A : Attacks n) (c : Labels n) (w : Binary n)
    {σ : Perm (Fin n)} (h : OrderedWithin c σ) :
    inv A (rename σ c) w =
      inv (fun i j => A (σ i) (σ j)) c (w ∘ σ) := by
  rw [inv,inv,internal_rename]
  unfold internal
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i < j ∧ c i = c j
  · simp only [ite_eq_left hij,edge_of_lt _ (h i j hij.1 hij.2),Function.comp_apply]
  simp only [ite_eq_right hij]

theorem slice_transport (A : Attacks n) (k : ℕ) (c : Labels n)
    {σ : Perm (Fin n)} (h : OrderedWithin c σ) :
    slice A (rename σ c) k = slice (fun i j => A (σ i) (σ j)) c k := by
  unfold slice
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2))) _ _ ?_
  intro w
  change _ = if ones (w ∘ σ) = k then X ^ inv _ _ (w ∘ σ) else 0
  rw [ones_perm,inv_transport A c w h]

theorem profile_transport (A : Attacks n) (k : ℕ) (c : Labels n)
    {σ : Perm (Fin n)} (h : OrderedWithin c σ) :
    profile A k (rename σ c) = profile (fun i j => A (σ i) (σ j)) k c := by
  simp only [profile,slice_transport A _ c h]

end CommonGraphs

end
end CommutingLifts
