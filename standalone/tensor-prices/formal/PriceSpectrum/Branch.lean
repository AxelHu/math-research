module

public import PriceSpectrum.Pieces

/-! Finding an exchangeable subtree with at most one full turn of leaves. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]
variable {N : Marks a} {i : Fin a}

theorem split_value (hp : 1 < p) (i : Fin a) :
    value p (mark (i-1) p) i = p^a := by
  rw [split_mark hp,mark_self,value_mark,sub_self,Fin.val_zero,pow_zero]
  have := power_pos hp a
  omega

theorem Above.branch {M : Marks a} (h : Above p M N) (hp : 1 < p)
    (hg : value p N i < value p M i) :
    ∃ F D, M = F+D ∧ Above p (F + mark i 1) N ∧
      Above p D (mark (i-1) p) ∧ value p D i = p^a := by
  obtain ⟨j,T,ht,hr⟩ := h.reduce hp (by rintro rfl; omega)
  by_cases e : i = j
  · subst j
    exact ⟨T,_,ht,hr,.refl ..,split_value hp i⟩
  have gap : value p N i < value p (T + mark j 1) i := by
    rwa [ht,value_add,split_mark hp,mark,ite_eq_right e,add_zero,← value_add] at hg
  have hsize : size (T + mark j 1) < size M := by rw [ht]; simp [hp]
  obtain ⟨F,D,hs,hf,hd,hD⟩ := hr.branch hp gap
  rcases split_entry hs with ⟨W,rfl,rfl⟩ | ⟨W,rfl,rfl⟩
  · exact ⟨_,D,ht.trans (add_right_comm _ _ _),
      (((Above.refl _ _).add (above_split hp j)).add (.refl ..)).trans hf, hd,hD⟩
  · refine ⟨F,_,ht.trans (add_assoc _ _ _),hf,
      ((Above.refl _ _).add (above_split hp j)).trans hd,?_⟩
    rwa [value_add,split_mark hp,mark,ite_eq_right e,add_zero,← value_add]
termination_by size M
decreasing_by exact hsize

theorem Above.singleton {M : Marks a} (h : Above p M N) (hp : 1 < p)
    (he : value p M i = value p N i) {F : Marks a} (hf : N = F + mark i 1) :
    ∃ W, M = W + mark i 1 ∧ ∀ D : Marks a,
      Above p D (mark (i-1) p) → Above p (W+D) (F + mark (i-1) p) := by
  subst N
  have hmi : 1 ≤ M i := by
    have hb := Nat.mul_le_mul_left p (h.bound (i+1))
    rw [value_succ hp,value_succ hp,he,Pi.add_apply,mark_self] at hb
    by_contra! hc
    rw [Nat.eq_zero_of_le_zero (by omega : M i ≤ 0),mul_zero] at hb
    have := Nat.mul_pos (by have := power_pos hp a;omega : 0 < p^a-1)
      (by omega : 0 < F i + 1)
    omega
  obtain ⟨W,rfl⟩ := peel hmi
  refine ⟨W,rfl,fun D hd => ⟨?_,?_,by simp [Nat.ne_of_gt hp.pos]⟩⟩
  · have hs := h.same
    rw [Same,value_add,value_add] at hs
    exact Same.add (Nat.ModEq.add_right_cancel' _ hs : Same p F W) hd.same
  · intro j
    have hb := h.bound j
    rw [value_add,value_add] at hb ⊢
    exact Nat.add_le_add (Nat.le_of_add_le_add_right hb) (hd.bound j)

end PhasePrices.Spectrum
