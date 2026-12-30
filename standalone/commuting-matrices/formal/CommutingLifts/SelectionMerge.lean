module
public import CommutingLifts.SelectionTable

/-!
# Merging exponent vectors before and after evaluation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial

variable {n l d e : ℕ}

theorem weight_eq_degree (x : YExp n) : weight (x : Powers n) = Finsupp.degree x := by
  rw [weight, Finsupp.degree_eq_sum]

theorem Merge.symm {x y : Powers n} {i j : Fin n} (h : Merge x y i j) : Merge y x i j :=
  ⟨fun k hi hj => (h.1 k hi hj).symm, h.2.symm⟩

theorem Merge.trans {x y z : Powers n} {i j : Fin n} (h : Merge x y i j)
    (g : Merge y z i j) : Merge x z i j :=
  ⟨fun k hi hj => (h.1 k hi hj).trans (g.1 k hi hj), h.2.trans g.2⟩

private theorem fuse_other (a : YExp n) {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) :
    Finsupp.mapDomain (fuse i j) a k = a k := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
  rw [sum_eq_single k]
  · simp [fuse, hi]
  · intro m _ hm
    rw [Finsupp.single_apply, ite_eq_right]
    unfold fuse
    split <;> grind
  · simp

private theorem fuse_pair (a : YExp n) {i j : Fin n} (hi : i ≠ j) :
    Finsupp.mapDomain (fuse i j) a j = a i + a j := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
  have h (k : Fin n) : (Finsupp.single (fuse i j k) (a k)) j =
      (if i = k then a k else 0) + if j = k then a k else 0 := by
    rw [Finsupp.single_apply]
    by_cases hk : k = i
    · subst k; simp [fuse, hi.symm]
    · simp [fuse, hk, Ne.symm hk]
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

theorem merge_of_fuse {a b : YExp n} {i j : Fin n} (hij : i ≠ j)
    (h : Finsupp.mapDomain (fuse i j) a = Finsupp.mapDomain (fuse i j) b) :
    Merge a b i j := by
  constructor
  · intro k hi hj
    rw [← fuse_other a hi hj, ← fuse_other b hi hj, h]
  · rw [← fuse_pair a hij, ← fuse_pair b hij, h]

/-- The vector of exponents from the original variables a and selected
variables b after evaluating on a word. -/
def exponents (a : YExp n) (b : YExp l) (w : Word n l) : YExp n :=
  a + Finsupp.mapDomain w b

theorem exponents_fuse (a : YExp n) (b : YExp l) (w : Word n l) (i j : Fin n) :
    Finsupp.mapDomain (fuse i j) (exponents a b w) =
    Finsupp.mapDomain (fuse i j) (exponents a b (flipWord w i j)) := by
  simp only [exponents, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp]
  have hh : fuse i j ∘ w = fuse i j ∘ flipWord w i j := by
    funext k; simp [fuse_swap]
  rw [hh]

theorem merge_membership {a b : YExp n} {i j : Fin n} (hij : i ≠ j) (x : Powers n)
    (h : Finsupp.mapDomain (fuse i j) a = Finsupp.mapDomain (fuse i j) b) :
    ((a : Powers n) ∈ (compositions n d).filter fun y => Merge x y i j) ↔
    ((b : Powers n) ∈ (compositions n d).filter fun y => Merge x y i j) := by
  have hd : Finsupp.degree a = Finsupp.degree b := by
    simpa only [Finsupp.degree_mapDomain] using congrArg Finsupp.degree h
  have hm := merge_of_fuse hij h
  simp only [mem_filter, mem_compositions, weight_eq_degree, hd]
  exact and_congr_right fun _ => ⟨fun h => h.trans hm, fun h => h.trans hm.symm⟩

end Plane

end
end CommutingLifts
