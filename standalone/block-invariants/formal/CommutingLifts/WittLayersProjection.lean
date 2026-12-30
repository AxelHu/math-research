module
public import CommutingLifts.WittLayersWeight

/-!
# Relation-cell projections bound the change of pivot and give spanning
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittLayers

open Finset
open scoped Classical

open Module

variable {k V J : Type*} [Field k] [AddCommGroup V] [Module k V] [DecidableEq J]

/-- A presentation of one parity of a periodic tensor. Each vector with
label I comes from the partial tensor on the pivot and I. The tests are
functionals factoring through projection to the specified relation cells. -/
structure Chart (k V J L : Type*) [Field k] [AddCommGroup V] [Module k V]
    [DecidableEq J] where
  pivot : J
  label : L → Finset J
  avoids : ∀ i, pivot ∉ label i
  inj : Function.Injective label
  basis : Basis L k V
  test : Finset J → V →ₗ[k] k
  diagonal : ∀ i, test (label i) (basis i) ≠ 0

namespace Chart
variable {L R : Type*} (A : Chart k V J L) (B : Chart k V J R)

/-- The full projection on a partial tensor is zero, since it lands in
a free periodic module. Missing a required cell gives zero as well. -/
def Compatible : Prop :=
  ∀ (S : Finset J) (i : R), ¬ S ⊂ insert B.pivot (B.label i) →
    A.test S (B.basis i) = 0

theorem diagonal_only (ha : A.Compatible A) (i j : L)
    (hle : (A.label j).card ≤ (A.label i).card) (hne : j ≠ i) :
    A.test (A.label i) (A.basis j) = 0 := by
  apply ha
  intro h
  have h' : A.label i ⊆ A.label j := by
    intro x hx
    rcases mem_insert.mp (h.1 hx) with he | hmem
    · exact (A.avoids i (he ▸ hx)).elim
    · exact hmem
  exact hne (A.inj (Finset.eq_of_subset_of_card_le h' hle).symm)

/-- No coefficient of larger cell degree is possible, even if the two
pivots are different. -/
theorem triangular [Fintype L] (ha : A.Compatible A) (hb : A.Compatible B)
    (i : R) (j : L) (hn : A.basis.repr (B.basis i) j ≠ 0) :
    (A.label j).card ≤ (B.label i).card := by
  let v := B.basis i
  let s := (A.basis.repr v).support
  have hj : j ∈ s := Finsupp.mem_support_iff.mpr hn
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image s (fun l => (A.label l).card) ⟨j, hj⟩
  have hdiag : A.test (A.label u) v ≠ 0 := by
    have hexp := A.basis.sum_repr v
    rw [← hexp, map_sum, Finset.sum_eq_single u]
    · rw [map_smul, smul_eq_mul]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hu) (A.diagonal u)
    · intro r _ hr
      rw [map_smul]
      by_cases hh : r ∈ s
      · rw [A.diagonal_only ha u r (hmax r hh) hr, smul_zero]
      · rw [Finsupp.notMem_support_iff.mp hh, zero_smul]
    · exact fun h => (h (mem_univ u)).elim
  have hsub : A.label u ⊂ insert B.pivot (B.label i) := by
    by_contra h
    exact hdiag (hb _ _ h)
  have hcard := Finset.card_lt_card hsub
  have hle := Finset.card_insert_le B.pivot (B.label i)
  have hh := hmax j hj
  omega

variable [Fintype J]

/-- An earlier high column or a combination of later low columns
generates every basis vector on the common edge. -/
theorem cover [Fintype L] [Fintype R] (hb : B.Compatible B) (hba : B.Compatible A)
    {m w : J → ℕ} (hm : ∀ j, 0 < m j) (step : ∀ j, m j < w j)
    (q : J → ℕ) (n : ℕ) (W : Submodule k V)
    (high : ∀ j, degree q m (A.label j) ≤ n → A.basis j ∈ W)
    (low : ∀ i, n < degree q w (B.label i) → B.basis i ∈ W) :
    W = ⊤ := by
  have hspan (j : L) : A.basis j ∈ W := by
    by_cases hj : degree q m (A.label j) ≤ n
    · exact high j hj
    rw [← B.basis.sum_repr (A.basis j)]
    apply Submodule.sum_mem
    intro i _
    by_cases he : B.basis.repr (A.basis j) i = 0
    · rw [he, zero_smul]; exact W.zero_mem
    have hc := B.triangular A hb hba j i he
    exact W.smul_mem _ (low i (lt_of_not_ge hj |>.trans_le (compare q hm step hc)))
  apply eq_top_iff.mpr
  rw [← A.basis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact hspan j

end Chart

end WittLayers

end
end CommutingLifts
