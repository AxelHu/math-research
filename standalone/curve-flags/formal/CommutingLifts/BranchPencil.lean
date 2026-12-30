module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring

/-!
# Counting subspaces with fixed hyperplane section
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Branch

open Module Finset
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [Fintype V]

scoped instance subspaceFintype : Fintype (Submodule K V) :=
  Fintype.ofInjective (fun S => (S : Set V)) SetLike.coe_injective

section Linear

variable {U H W D : Submodule K V}

omit [Fintype V] [Fintype K] in
lemma rank_jump (h : H ≤ W) (e : finrank K W = finrank K H + 1)
    (dw : D ≤ W) (dh : ¬D ≤ H) :
    D ⊔ H = W ∧ finrank K D = finrank K ↥(D ⊓ H) + 1 := by
  have h₁ : H < D ⊔ H :=
    lt_of_le_not_ge le_sup_right (fun t => dh (le_sup_left.trans t))
  have h₂ : D ⊔ H = W := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le dw h)
    have := Submodule.finrank_strictMono h₁
    exact e.le.trans this
  have := Submodule.finrank_sup_add_finrank_inf_eq D H
  rw [h₂] at this
  exact ⟨h₂, by omega⟩

omit [Fintype V] [Fintype K] in
lemma meet_rank (h : U ≤ H) (e : D ⊓ H = U) (j : finrank K D = finrank K U + 1)
    {x : V} (hx : x ∈ D) (n : x ∉ H) :
    U ⊔ Submodule.span K {x} = D := by
  have u : U ≤ D := e ▸ inf_le_left
  refine Submodule.eq_of_le_of_finrank_le
    (sup_le u ((Submodule.span_singleton_le_iff_mem x D).mpr hx)) ?_
  have nu : x ∉ U := fun t => n (h t)
  rw [Submodule.finrank_sup_span_singleton nu, j]

omit [Fintype K] in
lemma hyperplane (h : U < W) :
    ∃ H : Submodule K V, U ≤ H ∧ H ≤ W ∧ finrank K W = finrank K H + 1 := by
  let S := univ.filter fun D : Submodule K V => U ≤ D ∧ D < W
  have hs : U ∈ S := mem_filter.mpr ⟨mem_univ _, le_rfl, h⟩
  obtain ⟨H, ht, hmax⟩ := exists_max_image S (fun D => finrank K D) ⟨U, hs⟩
  obtain ⟨uh, hw⟩ := (mem_filter.mp ht).2
  obtain ⟨x, xw, xh⟩ := exists_mem_notMem_of_lt hw
  have sw : H ⊔ Submodule.span K {x} ≤ W :=
    sup_le hw.le ((Submodule.span_singleton_le_iff_mem x W).mpr xw)
  rcases sw.eq_or_lt with eq | lt
  · exact ⟨H, uh, hw.le, eq ▸ (Submodule.finrank_sup_span_singleton xh)⟩
  · have bound := hmax _ (mem_filter.mpr ⟨mem_univ _, uh.trans le_sup_left, lt⟩)
    rw [Submodule.finrank_sup_span_singleton xh] at bound
    omega

def outside (D H : Submodule K V) : Finset V :=
  (D : Set V).toFinset \ (H : Set V).toFinset

omit [FiniteDimensional K V] [Fintype K] in
@[simp] lemma mem_outside {v : V} :
    v ∈ outside D H ↔ v ∈ D ∧ v ∉ H := by
  simp [outside]

omit [FiniteDimensional K V] in
lemma outside_card (h : U ≤ D) (e : finrank K D = finrank K U + 1) :
    #(outside D U) = Fintype.card K ^ finrank K U * (Fintype.card K - 1) := by
  have mono : (U : Set V).toFinset ⊆ (D : Set V).toFinset := by
    intro x hx
    exact Set.mem_toFinset.mpr (h (Set.mem_toFinset.mp hx))
  rw [outside, card_sdiff_of_subset mono, Set.toFinset_card, Set.toFinset_card]
  change Fintype.card D - Fintype.card U = _
  rw [Module.card_eq_pow_finrank (K := K) (V := D),
      Module.card_eq_pow_finrank (K := K) (V := U), e, pow_succ, Nat.mul_sub, mul_one]

/-- The subspaces crossing a hyperplane with prescribed intersection U. -/
def extensions (U H W : Submodule K V) : Finset (Submodule K V) :=
  univ.filter fun D => D ≤ W ∧ ¬D ≤ H ∧ D ⊓ H = U

omit [FiniteDimensional K V] [Fintype K] in
@[simp] lemma mem_extensions :
    D ∈ extensions U H W ↔ D ≤ W ∧ ¬D ≤ H ∧ D ⊓ H = U := by
  simp [extensions]

/-- Count by distinguishing an outside vector, and then forgetting it. -/
theorem extensions_card (uh : U ≤ H) (hw : H ≤ W)
    (e : finrank K W = finrank K H + 1) :
    #(extensions U H W) = Fintype.card K ^ (finrank K H - finrank K U) := by
  let f (x : V) := U ⊔ Submodule.span K {x}
  have hf : ∀ x ∈ outside W H, f x ∈ extensions U H W := by
    intro x hx
    obtain ⟨xw, xh⟩ := mem_outside.mp hx
    have fw : f x ≤ W :=
      sup_le (uh.trans hw) ((Submodule.span_singleton_le_iff_mem x W).mpr xw)
    have fh : ¬f x ≤ H := fun h => xh (h
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
    have fx := (rank_jump hw e fw fh).2
    have nu : x ∉ U := fun xu => xh (uh xu)
    have fr : finrank K (f x) = finrank K U + 1 := Submodule.finrank_sup_span_singleton nu
    have eq : U = f x ⊓ H :=
      Submodule.eq_of_le_of_finrank_le (le_inf le_sup_left uh) (by omega)
    exact mem_extensions.mpr ⟨fw, fh, eq.symm⟩
  have fibers : ∀ D ∈ extensions U H W,
      ∑ _x ∈ (outside W H).filter (fun x => f x = D), (1 : ℕ) =
        Fintype.card K ^ finrank K U * (Fintype.card K - 1) := by
    intro D hd
    obtain ⟨dw, dh, meet⟩ := mem_extensions.mp hd
    have jump := (rank_jump hw e dw dh).2
    rw [meet] at jump
    have eq : (outside W H).filter (fun x => f x = D) = outside D U := by
      ext x
      rw [mem_filter, mem_outside, mem_outside]
      constructor
      · rintro ⟨⟨_, xh⟩, rfl⟩
        exact ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self x),
          fun xu => xh (uh xu)⟩
      · rintro ⟨xd, xu⟩
        have xh : x ∉ H := fun h => xu (meet ▸ (show x ∈ D ⊓ H from ⟨xd, h⟩))
        exact ⟨⟨dw xd, xh⟩, meet_rank uh meet jump xd xh⟩
    rw [eq, ← card_eq_sum_ones, outside_card (meet ▸ inf_le_left) jump]
  have q : 1 < Fintype.card K := Fintype.one_lt_card
  have pos : 0 < Fintype.card K ^ finrank K U * (Fintype.card K - 1) :=
    Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have total := sum_fiberwise_of_maps_to hf (fun _ => 1 : V → ℕ)
  rw [sum_const_nat fibers, ← card_eq_sum_ones, outside_card hw e] at total
  apply Nat.mul_right_cancel pos
  rw [total, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Submodule.finrank_mono uh)]

end Linear

end Branch

end
end CommutingLifts
