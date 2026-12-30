module
public import CommutingLifts.JetNextAtoms
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# First-mode antisymmetry and the double-root terms of the second mode
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetNext

open Finset
open scoped Classical

namespace Tags
variable {A K W : Type*} [AddCommMonoid K]

abbrev Index (A : Type*) := Edge A × Edge A

/-- Distinct multiset labels have disjoint support in a word basis. -/
def Separated (tag : Edge A → Edge A → Multiset (Edge A))
    (s : Finset (Index A)) (F : Index A → W → K) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ v, F x v ≠ 0 → F y v ≠ 0 →
    tag x.1 x.2 = tag y.1 y.2

variable {s : Finset (Index A)} {F : Index A → W → K}
  {a b : Edge A} {tag : Edge A → Edge A → Multiset (Edge A)}

lemma separate (hs : Separated tag s F) (hzero : ∀ v, ∑ x ∈ s, F x v = 0)
    {t : Finset (Index A)} (sub : t ⊆ s)
    (ht : ∀ x ∈ t, ∀ y ∈ s, tag y.1 y.2 = tag x.1 x.2 → y ∈ t)
    (v : W) : ∑ x ∈ t, F x v = 0 := by
  by_cases h : ∀ x ∈ t, F x v = 0
  · exact sum_eq_zero h
  push Not at h
  obtain ⟨x,hx,ne⟩ := h
  rw [sum_subset sub, hzero]
  intro y hy no
  by_contra e
  exact no (ht x hx y hy (hs y hy x (sub hx) v e ne))

lemma one (hs : Separated tag s F) (hzero : ∀ v, ∑ x ∈ s, F x v = 0)
    (hab : (a,b) ∈ s)
    (he : ∀ p q, (p,q) ∈ s → tag p q = tag a b → p = a ∧ q = b) :
    F (a,b) = 0 := by
  funext v
  have H : {(a,b)} ⊆ s := singleton_subset_iff.mpr hab
  have h := separate hs hzero H (by
    intro x hx y hy e
    rw [mem_singleton.mp hx] at e
    exact mem_singleton.mpr (Prod.ext (he _ _ hy e).1 (he _ _ hy e).2)) v
  simpa using h

theorem first_zero (hs : Separated pair s F) (hzero : ∀ v, ∑ x ∈ s, F x v = 0)
    (hab : (a,b) ∈ s) (row : ∀ x ∈ s, x.1.1 = a.1)
    (hsep : a.1 ≠ b.1 ∨ b = a) : F (a,b) = 0 :=
  one hs hzero hab fun _ _ hm e => pair_unique e (row _ hm) hsep

theorem first_skew (hs : Separated pair s F) (hzero : ∀ v, ∑ x ∈ s, F x v = 0)
    (hab : (a,b) ∈ s) (hba : (b,a) ∈ s) (ne : a ≠ b) :
    ∀ v, F (a,b) v + F (b,a) v = 0 := by
  intro v
  have neq : (a,b) ≠ (b,a) := fun he => ne (congrArg Prod.fst he)
  have sub : {(a,b), (b,a)} ⊆ s := insert_subset hab (singleton_subset_iff.mpr hba)
  rw [← sum_pair (f := fun x => F x v) neq]
  apply separate hs hzero sub
  rintro ⟨p,q⟩ hx ⟨i,j⟩ _ h
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hx ⊢
  rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact unordered h
  · exact (unordered h).symm

theorem second_zero (hs : Separated long s F) (hzero : ∀ v, ∑ x ∈ s, F x v = 0)
    (hab : (a,b) ∈ s) (row : ∀ x ∈ s, x.1.1 = a.1)
    (hsep : a.1 ≠ b.1 ∨ b = a ∨ b = after a) : F (a,b) = 0 :=
  one hs hzero hab fun _ _ hm e => long_unique e (row _ hm) hsep
end Tags

end JetNext

end
end CommutingLifts
