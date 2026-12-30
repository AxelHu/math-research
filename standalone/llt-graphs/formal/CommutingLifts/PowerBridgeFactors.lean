module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Ring

/-!
# Complementary factors on the Boolean lattice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PowerBridge

open Finset
open scoped Classical

namespace Lines

variable {R ι : Type*} [CommRing R] [DecidableEq ι]

/-- Evaluate the product of the indicated linear factors at a chosen root. -/
def gap (z : ι → R) (i : ι) (S : Finset ι) : R :=
  ∏ j ∈ S, (z i - z j)

theorem gap_insert (z : ι → R) (i j : ι) (S : Finset ι) (hj : j ∉ S) :
    gap z i (insert j S) = (z i - z j) * gap z i S :=
  prod_insert hj

omit [DecidableEq ι] in
theorem gap_zero (z : ι → R) (i : ι) (S : Finset ι) (hi : i ∈ S) :
    gap z i S = 0 :=
  prod_eq_zero hi (sub_self _)

theorem gap_cancel (z : ι → R) (i j : ι) (S : Finset ι)
    (hi : i ∉ S) (hj : j ∉ S) :
    gap z i (insert j S) * gap z j S +
      gap z j (insert i S) * gap z i S = 0 := by
  rw [gap_insert _ _ _ _ hj, gap_insert _ _ _ _ hi]
  ring

variable [Fintype ι]

def derivative (z : ι → R) (i : ι) : R :=
  gap z i (univ.erase i)

theorem partition (z : ι → R) (i : ι) (S : Finset ι) (hi : i ∉ S) :
    gap z i S * gap z i (insert i S)ᶜ = derivative z i := by
  have disj : Disjoint S (insert i S)ᶜ := by
    simp [disjoint_left]
    exact fun _ h _ => h
  have eq : S ∪ (insert i S)ᶜ = univ.erase i := by
    ext j
    by_cases h : j = i
    · subst j
      simp [hi]
    · simp [h, em]
  unfold derivative gap
  rw [← prod_union disj, eq]

theorem outside_insert (i j : ι) (S : Finset ι) (hj : j ∉ S) (h : i ≠ j) :
    (insert i S)ᶜ = insert j (insert j (insert i S))ᶜ := by
  ext k
  by_cases e : k = j
  · subst k
    simp [hj, Ne.symm h]
  · simp [e]

theorem outside_erase (i j : ι) (S : Finset ι) (h : i ≠ j) :
    (insert i (S.erase j))ᶜ = insert j (insert i S)ᶜ := by
  ext k
  by_cases e : k = j
  · subst k
    simp [Ne.symm h]
  · simp [e]

omit [Fintype ι] in
theorem select (z : ι → R) (S : Finset ι) {i j : ι}
    (hi : i ∉ S) (hj : j ∈ insert i S) :
    gap z j S = if j = i then gap z i S else 0 := by
  rcases mem_insert.mp hj with h|h
  · subst j
    simp
  · have hn : j ≠ i := by
      rintro rfl
      contradiction
    simp [hn, gap_zero z j S h]

end Lines

end PowerBridge

end
end CommutingLifts
