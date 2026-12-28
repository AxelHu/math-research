module
public import CommutingLifts.CollisionsEdgeCounts

/-!
# Möbius cancellation of the constant and one-edge parts with three colors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset Polynomial
open scoped Classical

namespace Four

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s m n : ℕ}


attribute [local instance] ChainWeight.partType
open Bridge

def A : Clr 2 := none
def B : Clr 2 := some 0
def D : Clr 2 := some 1

theorem cases_three (a : Clr 2) : a = A ∨ a = B ∨ a = D := by
  rcases a with _|i
  · exact Or.inl rfl
  fin_cases i <;> first | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

theorem eq_top_of_three {π : Part 2} (hab : π A B) (had : π A D) : π = ⊤ := by
  have ht (a : Clr 2) : π A a := by
    rcases cases_three a with rfl|rfl|rfl
    · exact π.refl _
    · exact hab
    exact had
  exact top_le_iff.mp fun a b _ => π.trans (π.symm (ht a)) (ht b)

theorem proper_merge (a b : Clr 2) : Bridge.merge a b ≠ ⊤ := by
  intro h
  have e : Bridge.merge a b A B ∧ Bridge.merge a b A D := by rw [h]; exact ⟨trivial,trivial⟩
  rw [merge_iff,merge_iff] at e
  have hab : A ≠ B := by decide
  have had : A ≠ D := by decide
  have hbd : B ≠ D := by decide
  grind

variable {M : Type*} [AddCommGroup M]

theorem vanish_above {p : Part 2} (h : p ≠ ⊤) (x : M) :
    (∑ π : Part 2, Series.mu π • (if p ≤ π then x else 0)) = 0 := by
  simp only [smul_ite,smul_zero,← sum_filter,← sum_smul]
  have he : (∑ π : Part 2 with p ≤ π, Series.mu π) = 0 := by
    simpa only [ChainWeight.factorial,Series.mu] using ChainWeight.sum_above p h
  rw [he,zero_smul]

theorem vanish_const (x : M) :
    (∑ π : Part 2, Series.mu π • x) = 0 := by
  have he : (⊥ : Part 2) ≠ ⊤ := by
    intro h
    have : (⊥ : Part 2) A B := by rw [h]; trivial
    exact (show A ≠ B by decide) this
  simpa only [ite_eq_left bot_le] using vanish_above he x

theorem merge_le_iff (a b : Clr 2) (π : Part 2) : Bridge.merge a b ≤ π ↔ π a b := by
  constructor
  · exact fun h => h ((merge_iff _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  · intro h i j ht
    rcases (merge_iff _ _ _ _).mp ht with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact π.refl _
    · exact h
    exact π.symm h

theorem vanish_join (a b : Clr 2) (x : M) :
    (∑ π : Part 2, Series.mu π • (if π a b then x else 0)) = 0 := by
  simpa only [merge_le_iff] using vanish_above (proper_merge a b) x

omit [Fintype C] [Fintype T] in
theorem vanish_edges (g : Grid V C T) (c : T → Clr 2) (x : M) :
    (∑ π : Part 2, Series.mu π • ((retained g c π).card • x)) = 0 := by
  have hs (π : Part 2) : (retained g c π).card • x =
      ∑ p ∈ darts g, if π (c (g.tag p.1)) (c (g.tag p.2)) then x else 0 := by
    rw [← sum_filter,sum_const]
    rfl
  simp only [hs,smul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun _ _ => vanish_join _ _ _

omit [Fintype C] [Fintype T] in
theorem vanish_affine (g : Grid V C T) (c : T → Clr 2) (n m : ℕ) :
    (∑ π : Part 2, Series.mu π • affinePart n (retained g c π).card m) = 0 := by
  simp only [affinePart,smul_add,sum_add_distrib,vanish_const,vanish_edges,add_zero]

end Four

end Collisions

end
end CommutingLifts
