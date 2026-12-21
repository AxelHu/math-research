import PhaseDetection.AffineCover

/-!
# A surviving line and the cost of sparse queries

The same covering lemma applies to a decision path and to the
queries involving a fixed coordinate of a nonadaptive list.
-/

namespace PhaseDetection.Search

open Finset
open scoped Classical

variable {F V I J : Type*} [Field F] [Fintype F]
variable [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Restrict to the kernel of a reference row and omit this row.
Each remaining row can cover at most one hyperplane per shift. -/
theorem shifts_bound (s : Finset I) (l : I → V →ₗ[F] F) (e : V) (i : I)
    (hi : i ∈ s) (hne : ∀ j ∈ s, l j e ≠ 0)
    (shifts : Finset F) (hs : ∀ c ∈ shifts, c ≠ 0)
    (cover : ∀ x : V, x ≠ 0 → l i x = 0 →
      ∃ j ∈ s, ∃ c ∈ shifts, l j x = c * l j e) :
    (Fintype.card F - 1) * (Module.finrank F V - 1) ≤ (s.card - 1) * shifts.card := by
  let U := LinearMap.ker (l i)
  let a : I × F → U →ₗ[F] F := fun z =>
    (z.2 * l z.1 e)⁻¹ • (l z.1).comp U.subtype
  have dim : Module.finrank F V - 1 = Module.finrank F U := by
    have nz : l i ≠ 0 := by
      intro he
      exact hne i hi (by rw [he]; rfl)
    rw [← Module.Dual.finrank_ker_add_one_of_ne_zero nz, Nat.add_sub_cancel]
  rw [dim, ← card_erase_of_mem hi, ← card_product]
  apply affine_cover _ a
  intro x hx
  have ne : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨j, hj, c, hc, he⟩ := cover x.val ne x.property
  have nz := mul_ne_zero (hs c hc) (hne j hj)
  have hji : j ≠ i := by
    rintro rfl
    exact nz (he.symm.trans x.property)
  refine ⟨(j,c), mem_product.mpr ⟨mem_erase.mpr ⟨hji, hj⟩, hc⟩, ?_⟩
  change (c * l j e)⁻¹ * l j x.val = 1
  rw [he, inv_mul_cancel₀ nz]

/-- A nonempty collection of nonzero answers with a single surviving
line certifies a lower bound on the length of the decision path. -/
theorem surviving_line (s : Finset I) (l : I → V →ₗ[F] F) (e : V)
    (hs : s.Nonempty) (hne : ∀ j ∈ s, l j e ≠ 0)
    (only : ∀ x : V, (∀ j ∈ s, l j x ≠ 0) → ∃ t : F, x = t • e) :
    1 + (Fintype.card F - 1) * (Module.finrank F V - 1) ≤ s.card := by
  obtain ⟨i, hi⟩ := hs
  have cov (x : V) (hx : x ≠ 0) (hz : l i x = 0) :
      ∃ j ∈ s, ∃ c ∈ ({-1} : Finset F), l j x = c * l j e := by
    by_contra! h
    have alive : ∀ j ∈ s, l j (x + e) ≠ 0 := by
      intro j hj
      rw [map_add, Ne, add_eq_zero_iff_eq_neg]
      simpa only [neg_one_mul] using h j hj (-1) (mem_singleton_self _)
    obtain ⟨t, ht⟩ := only _ alive
    have val := congrArg (l i) ht
    rw [map_add, hz, zero_add, map_smul, smul_eq_mul] at val
    have he : t = 1 := mul_right_cancel₀ (hne i hi) (val.symm.trans (one_mul _).symm)
    rw [he, one_smul] at ht
    exact hx (add_right_cancel (ht.trans (zero_add _).symm))
  have b := shifts_bound s l e i hi hne {-1} (by simp) cov
  rw [card_singleton, mul_one] at b
  have pos := card_pos.mpr (show s.Nonempty from ⟨i, hi⟩)
  omega

/-- Zero tests separate vectors up to one nonzero multiplier.
In particular zero must also be distinguished. -/
def Separates (s : Finset I) (l : I → V →ₗ[F] F) : Prop :=
  ∀ x y : V, (∀ i ∈ s, l i x = 0 ↔ l i y = 0) → ∃ u : F, u ≠ 0 ∧ x = u • y

/-- Every fixed nonzero direction must occur in many tests. For
a coordinate direction this counts the rows that actually use it. -/
theorem direction_count (s : Finset I) (l : I → V →ₗ[F] F)
    (sep : Separates s l) (hF : (2 : F) ≠ 0) {e : V} (he : e ≠ 0) :
    2 + (Fintype.card F - 1) * (Module.finrank F V - 1) ≤
      2 * (s.filter fun j => l j e ≠ 0).card := by
  let t := s.filter fun j => l j e ≠ 0
  have ht : t.Nonempty := by
    by_contra no
    have hz (j : I) (hj : j ∈ s) : l j e = 0 := by
      by_contra ne
      exact no ⟨j, mem_filter.mpr ⟨hj, ne⟩⟩
    obtain ⟨u, _, hu⟩ := sep e 0 (fun j hj => by simp [hz j hj])
    exact he (by simpa only [smul_zero] using hu)
  obtain ⟨i, hi⟩ := ht
  have nonzero : ∀ j ∈ t, l j e ≠ 0 := fun j hj => (mem_filter.mp hj).2
  have cov (x : V) (hx : x ≠ 0) (hz : l i x = 0) :
      ∃ j ∈ t, ∃ c ∈ ({1,-1} : Finset F), l j x = c * l j e := by
    by_contra! h
    have indist (j : I) (hj : j ∈ s) : l j (x + e) = 0 ↔ l j (x - e) = 0 := by
      rw [map_add, map_sub]
      by_cases h0 : l j e = 0
      · rw [h0, add_zero, sub_zero]
      have mem : j ∈ t := mem_filter.mpr ⟨hj, h0⟩
      rw [add_eq_zero_iff_eq_neg, sub_eq_zero]
      exact iff_of_false (by simpa using h j mem (-1) (by simp))
        (by simpa using h j mem 1 (by simp))
    obtain ⟨u, _, hu⟩ := sep _ _ indist
    have val := congrArg (l i) hu
    rw [map_add, map_smul, map_sub, hz, zero_add, zero_sub, smul_eq_mul, mul_neg,
      ← neg_mul] at val
    have hu' : -u = 1 := mul_right_cancel₀ (nonzero i hi) (val.symm.trans (one_mul _).symm)
    rw [neg_eq_iff_eq_neg.mp hu', neg_one_smul, neg_sub, sub_eq_neg_add] at hu
    have hxx : x = -x := add_right_cancel hu
    exact (smul_ne_zero hF hx) (by rw [two_smul, ← sub_neg_eq_add, hxx.symm, sub_self])
  have ne : (1 : F) ≠ -1 := by
    intro eq
    exact hF (by rw [← one_add_one_eq_two, eq_neg_iff_add_eq_zero.mp eq])
  have b := shifts_bound t l e i hi nonzero {1,-1} (by simp) cov
  rw [card_pair ne] at b
  have pos := card_pos.mpr (show t.Nonempty from ⟨i, hi⟩)
  change _ ≤ 2 * t.card
  omega

/-- More generally the double count applies to any list of nonzero
directions. Taking a basis gives the stated query-width lower bound. -/
theorem width_bound [Fintype J] (s : Finset I) (l : I → V →ₗ[F] F)
    (sep : Separates s l) (hF : (2 : F) ≠ 0) (e : J → V) (he : ∀ j, e j ≠ 0)
    {w : ℕ} (width : ∀ i ∈ s, (univ.filter fun j => l i (e j) ≠ 0).card ≤ w) :
    Fintype.card J * (2 + (Fintype.card F - 1) * (Module.finrank F V - 1)) ≤
      2 * (s.card * w) := by
  have double :
      ∑ j, (s.filter fun i => l i (e j) ≠ 0).card =
        ∑ i ∈ s, (univ.filter fun j => l i (e j) ≠ 0).card := by
    simp only [card_filter]
    rw [sum_comm]
  calc
    _ = ∑ _j : J, (2 + (Fintype.card F - 1) * (Module.finrank F V - 1)) := by simp
    _ ≤ ∑ j, 2 * (s.filter fun i => l i (e j) ≠ 0).card :=
      sum_le_sum (fun j _ => direction_count s l sep hF (he j))
    _ = 2 * ∑ i ∈ s, (univ.filter fun j => l i (e j) ≠ 0).card := by
      rw [← mul_sum, double]
    _ ≤ 2 * ∑ _i ∈ s, w := Nat.mul_le_mul_left _ (sum_le_sum width)
    _ = _ := by simp

end PhaseDetection.Search
