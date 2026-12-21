import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Choose

/-!
# Simultaneous reduction to independent columns

Section 7 of paper 317 uses a module of measures which is not assumed to be
torsion-free. Only the factors of the common denominator live in a domain.
The reduction below also covers the empty independent family.
-/

namespace ProfileRigidity

variable {ι M : Type*} [AddCommGroup M]

/-- A largest independent subfamily and a single nonzero multiplier expressing
every column in its span. The chosen subfamily need not span before scaling. -/
structure ColumnReduction (R : Type*) [CommRing R] [Module R M] (x : ι → M) where
  basis : Finset ι
  independent : LinearIndepOn R x (basis : Set ι)
  largest : ∀ J : Finset ι, LinearIndepOn R x (J : Set ι) → J.card ≤ basis.card
  den : R
  den_ne_zero : den ≠ 0
  coeff : ι → ι → R
  expand : ∀ j, den • x j = ∑ i ∈ basis, coeff j i • x i
  diagonal : ∀ j ∈ basis, coeff j j = den
  offDiagonal : ∀ j ∈ basis, ∀ i, i ≠ j → coeff j i = 0
  den_of_full : (∀ j, j ∈ basis) → den = 1

section Construction

variable (R : Type*) [CommRing R] [Module R M]

/-- For an exterior column the coefficient of that column cannot vanish
in a nontrivial dependence on the enlarged family. -/
private theorem exteriorRelation (x : ι → M) (I : Finset ι)
    (hind : LinearIndepOn R x (I : Set ι))
    (hmax : ∀ J : Finset ι, LinearIndepOn R x (J : Set ι) → J.card ≤ I.card)
    (j : ι) (hj : j ∉ I) :
    ∃ c : R, ∃ u : ι → R, c ≠ 0 ∧ c • x j = ∑ i ∈ I, u i • x i := by
  classical
  have hdep : ¬LinearIndepOn R x ((insert j I : Finset ι) : Set ι) := by
    intro h
    have hcard := hmax (insert j I) h
    rw [Finset.card_insert_of_notMem hj] at hcard
    exact Nat.not_succ_le_self _ hcard
  obtain ⟨f, hf, i, hi, hn⟩ := not_linearIndepOn_finset_iff.mp hdep
  rw [Finset.sum_insert hj] at hf
  refine ⟨f j, fun k => -f k, ?_, ?_⟩
  · intro hz
    rw [hz, zero_smul, zero_add] at hf
    rcases Finset.mem_insert.mp hi with h | h
    · exact hn (h.symm ▸ hz)
    · exact hn (linearIndepOn_finset_iff.mp hind f hf i h)
  · simp only [neg_smul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hf

/-- A finite family in an arbitrary module over a domain admits simultaneous
reduction. The construction multiplies only the exterior denominators,
putting the factor one on each retained index. -/
theorem existsColumnReduction [IsDomain R] [Fintype ι] (x : ι → M) :
    Nonempty (ColumnReduction R x) := by
  classical
  let candidates := (Finset.univ : Finset ι).powerset.filter
    (fun J : Finset ι => LinearIndepOn R x (J : Set ι))
  have hmem (J : Finset ι) : J ∈ candidates ↔ LinearIndepOn R x (J : Set ι) := by
    simp [candidates]
  have hex : candidates.Nonempty := by
    refine ⟨∅, (hmem _).mpr ?_⟩
    simpa only [Finset.coe_empty] using linearIndepOn_empty R x
  obtain ⟨I, hI, htop⟩ := Finset.exists_max_image candidates Finset.card hex
  have hind := (hmem I).mp hI
  have hmax (J : Finset ι) (hJ : LinearIndepOn R x (J : Set ι)) : J.card ≤ I.card :=
    htop J ((hmem J).mpr hJ)
  have hrows (j : ι) : ∃ c : R, ∃ u : ι → R, c ≠ 0 ∧
      c • x j = ∑ i ∈ I, u i • x i ∧
      (j ∈ I → c = 1 ∧ u j = 1 ∧ ∀ i, i ≠ j → u i = 0) := by
    by_cases hj : j ∈ I
    · refine ⟨1, fun i => if i = j then 1 else 0, one_ne_zero, ?_, ?_⟩
      · simp [ite_smul, hj]
      · exact fun _ => ⟨rfl, if_pos rfl, fun _ h => if_neg h⟩
    · obtain ⟨c, u, hc, hu⟩ := exteriorRelation R x I hind hmax j hj
      exact ⟨c, u, hc, hu, fun h => (hj h).elim⟩
  choose c u hc hu hdiag using hrows
  let rest (j : ι) := ∏ k ∈ Finset.univ.erase j, c k
  have hprod (j : ι) : rest j * c j = ∏ k, c k :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  refine ⟨⟨I, hind, hmax, ∏ k, c k, Finset.prod_ne_zero_iff.mpr (fun i _ => hc i),
    fun j i => rest j * u j i, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    rw [← hprod j, mul_smul, hu j, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_smul (rest j) (u j i) (x i)).symm
  · intro j hj
    change rest j * u j j = ∏ k, c k
    rw [← hprod j, (hdiag j hj).1, (hdiag j hj).2.1]
  · intro j hj i hi
    change rest j * u j i = 0
    rw [(hdiag j hj).2.2 i hi, mul_zero]
  · intro hall
    exact Finset.prod_eq_one fun j _ => (hdiag j (hall j)).1

end Construction

variable {R : Type*} [CommRing R] [Module R M] {x : ι → M}

/-- The empty case gives a common nonzero annihilator. It does not force
the original columns themselves to vanish. -/
theorem ColumnReduction.annihilate_of_empty (B : ColumnReduction R x)
    (h : B.basis = ∅) (j : ι) : B.den • x j = 0 := by
  simpa only [h, Finset.sum_empty] using B.expand j

end ProfileRigidity
