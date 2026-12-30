module
public import CommutingLifts.PairedFlagsRelator
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Reduction in the ideal of earlier factorial determinants
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PairedFlags

open Finset
open scoped Classical

namespace Newton

open PowerSeries

variable {R S ι : Type*} [CommRing R] [CommRing S] [DecidableEq ι] [Fintype ι]

theorem map_geo (f : R →+* S) (u : R) :
    PowerSeries.map f (geo u) = geo (f u) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_map, geo, geo, coeff_mk, coeff_mk, map_pow]

omit [DecidableEq ι] in
theorem map_relation (f : R →+* S) (u : ℕ → R) (A L : ι → ℕ) (b m : ℕ) :
    f (relation u A L b m) = relation (f ∘ u) A L b m := by
  unfold relation
  rw [← coeff_map]
  simp only [map_mul, map_prod, lin, map_sub, map_one, PowerSeries.map_C,
    PowerSeries.map_X, map_geo, Function.comp_apply]

theorem map_det (f : R →+* S) (d : ℕ) (u : ℕ → R) (A L : ι → ℕ) :
    f (table (columns d u A) L).det = (table (columns d (f ∘ u) A) L).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  change f (columns d u A (L j) i) = columns d (f ∘ u) A (L j) i
  simp [columns, map_prod]

theorem reduce (d : ℕ) (u : ℕ → R) (A L : ι → ℕ)
    (hA : ∀ i, 0 < A i ∧ A i ≤ d) (hL : ∀ j, L j ≤ d)
    (I : Ideal R) (hlow : ∀ H < L, (table (columns d u A) H).det ∈ I)
    (b m : ℕ) (hm : (below A b).card - (below L b).card < m) :
    relation u A L b m * (table (columns d u A) L).det ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_relation, map_det]
  apply annihilator _ _ _ _ hA hL _ b m hm
  intro H h
  rw [← map_det, Ideal.Quotient.eq_zero_iff_mem]
  exact hlow H h

/-- Cancel the common alternating factor only in the original domain. -/
theorem reduce_normalized [IsDomain R] (d : ℕ) (u : ℕ → R) (A L : ι → ℕ)
    (hA : ∀ i, 0 < A i ∧ A i ≤ d) (hL : ∀ j, L j ≤ d)
    (D g : R) (hD : D ≠ 0) (hg : (table (columns d u A) L).det = D * g)
    (I : Ideal R) (hlow : ∀ H < L, ∃ x ∈ I, D * x = (table (columns d u A) H).det)
    (b m : ℕ) (hm : (below A b).card - (below L b).card < m) :
    relation u A L b m * g ∈ I := by
  let J : Ideal R := Submodule.map (LinearMap.mul R R D) I
  have h : ∀ H < L, (table (columns d u A) H).det ∈ J := by
    intro H h
    exact hlow H h
  obtain ⟨x,hx,hxe⟩ := reduce d u A L hA hL J h b m hm
  change D * x = _ at hxe
  rw [hg, mul_left_comm] at hxe
  rwa [← mul_left_cancel₀ hD hxe]

end Newton

end PairedFlags

end
end CommutingLifts
