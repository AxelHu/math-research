import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Rank and price of the extra coordinate

Here U is any invariant subspace of the augmented source, A the observed
linear map on U, and C the calendar coordinate. No splitting of U is assumed.
-/

open LinearMap Module
open scoped Classical
namespace PinnedBands

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [FiniteDimensional ℝ U]

/-- A dimension identity for a joint reading. -/
theorem joint_rank (A : U →ₗ[ℝ] V) (C : U →ₗ[ℝ] W) :
    finrank ℝ (range (A.prod C)) =
      finrank ℝ (range (A.domRestrict (ker C))) + finrank ℝ (range C) := by
  have he : ker (A.domRestrict (ker C)) =
      Submodule.comap (ker C).subtype (ker (A.prod C)) := by
    ext ⟨x,hx⟩
    simp [mem_ker]
  have hle : ker (A.prod C) ≤ ker C := by
    rw [ker_prod]
    exact inf_le_right
  have h := (A.domRestrict (ker C)).finrank_range_add_finrank_ker
  rw [he, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
  have h₁ := (A.prod C).finrank_range_add_finrank_ker
  have h₂ := C.finrank_range_add_finrank_ker
  omega

omit [FiniteDimensional ℝ U] in
theorem scalar_rank (C : U →ₗ[ℝ] ℝ) (hc : C ≠ 0) :
    finrank ℝ (range C) = 1 := by
  have hx : ∃ x, C x ≠ 0 := by
    by_contra! h
    exact hc (LinearMap.ext h)
  obtain ⟨x,hx⟩ := hx
  have hs : Function.Surjective C := by
    intro y
    refine ⟨(y / C x) • x, ?_⟩
    rw [map_smul, smul_eq_mul]
    field_simp
  rw [range_eq_top.mpr hs]
  simp

/-- Joint rank plus quotient dimension reaches target rank plus calendar
dimension. The price is the quotient dimension after deleting U, while the
source number is the original price for the calendar kernel within U. -/
theorem calendar_price (A : U →ₗ[ℝ] V) (C : U →ₗ[ℝ] ℝ)
    {price source lost cal : ℝ} {k : ℕ}
    (hc : cal ≤ 1) (hp : 0 ≤ price)
    (hvisible : C = 0 → cal ≤ price)
    (hrest : source - lost ≤ price + if C = 0 then 0 else 1)
    (hstrict : finrank ℝ (range (A.domRestrict (ker C))) < k →
      k + cal + lost ≤ (finrank ℝ (range (A.domRestrict (ker C))) : ℝ) + source) :
    k + cal ≤ (finrank ℝ (range (A.prod C)) : ℝ) + price := by
  rw [joint_rank, Nat.cast_add]
  let d := finrank ℝ (range (A.domRestrict (ker C)))
  by_cases h : C = 0
  · rw [if_pos h] at hrest
    have hz : (finrank ℝ (range C) : ℝ) = 0 := by simp [h]
    rw [hz]
    by_cases hdk : d < k
    · linarith [hstrict hdk]
    · have hkd : (k : ℝ) ≤ d := by exact_mod_cast Nat.le_of_not_lt hdk
      change (k : ℝ) + cal ≤ (d : ℝ) + _ + price
      linarith [hvisible h]
  · rw [if_neg h] at hrest
    rw [scalar_rank C h, Nat.cast_one]
    by_cases hdk : d < k
    · linarith [hstrict hdk]
    · have hkd : (k : ℝ) ≤ d := by exact_mod_cast Nat.le_of_not_lt hdk
      change (k : ℝ) + cal ≤ (d : ℝ) + _ + price
      linarith

end PinnedBands
