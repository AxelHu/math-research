module
public import PriceTriangle.Blocks

/-!
# The matching certificate at one site

When all readings are at the same point there is just one nonempty
incidence in each singleton family. If the three masses sum to κ,
the lower bound is attained. This is the finite incidence statement
that applies at a Fermat point.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open Finset Module

namespace Incidence

/-- All readings hit the same cut. Empty incidences have zero rank and
are discarded. -/
def together (I : Type*) [Fintype I] (d : ℝ) (hd : 0 ≤ d) : Incidence I Unit where
  hits _ := univ
  mass _ := d
  nonneg _ := hd

variable {I K V : Type*} [Fintype I] [Field K] [AddCommGroup V] [Module K V]

theorem together_load [DecidableEq I] (i : I) (d : ℝ) (hd : 0 ≤ d) :
    (together I d hd).load i = d := by
  simp [load,together]

theorem together_price (v : I → V) (d : ℝ) (hd : 0 ≤ d) :
    (together I d hd).price K v ≤ (Fintype.card I : ℝ) * d := by
  rw [price,Charges.cost,Fintype.sum_unique]
  change d * (Set.finrank K (v '' ↑(univ : Finset I)) : ℝ) ≤ _
  rw [mul_comm _ d,Finset.coe_univ,Set.image_univ]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (finrank_range_le_card (R := K) v)) hd

end Incidence

variable {K G : Type*} [Field K] [CommGroup G]

/-- The nr-reading construction attains the exact cut charge. The cost
of the unweighted triangle is not included in this increment. -/
theorem blocks_exact (N R : Type*) [Fintype N] [Fintype R] (χ q : K → G)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v) (hinj : Function.Injective χ)
    (hq : ∀ x y, χ (x*y) = (q x)⁻¹ * (q y)⁻¹ * q (x+y))
    (α β γ κ : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ)
    (hs : α + β + γ = κ) (p : ℝ) (hp : 1 ≤ p) :
    let A := Incidence.together (N × R) α ha
    let B := Incidence.together (N × R) β hb
    let C := Incidence.together (N × R) γ hc
    let a := leftEntry (K := K) N R
    let b := rightEntry (K := K) N R
    ∃ u v : (N → R → K × K) → G,
      (∀ x y, productPhase N (productPhase R (elementary χ)) x y =
        factors a b (fun _ => q) u v (fun _ => 1) x y) ∧
      (A.price K b + B.price K a + C.price K (a-b)) * Real.log p =
        (Fintype.card N : ℝ) * Fintype.card R * κ * Real.log p := by
  classical
  intro A B C a b
  have hf := block_factorization N R χ q hq
  refine ⟨_,_,hf,le_antisymm ?_ ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hp)
    have h := add_le_add (add_le_add (Incidence.together_price (K := K) b α ha)
      (Incidence.together_price (K := K) a β hb)) (Incidence.together_price (K := K) (a-b) γ hc)
    rw [← mul_add,← mul_add,hs,Fintype.card_prod,Nat.cast_mul] at h
    exact h
  · apply blocks_price N R χ hadd hinj a b _ _ _ _ hf A B C κ _ p hp
    intro i
    simp only [A,B,C,Incidence.together_load,hs,le_refl]

end PhasePrices.Triangle
