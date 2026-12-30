module
public import PriceMixed.Profile

@[expose] public section

/-!
# Passing to two independent coordinate sets

The two invertible minors are expressed by bijections onto the selected
rows. They can have different parameter sets. They give the independence
across rows needed for the product bound, even though the other output
coordinates need not be independent after either shift.
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {I J R W U V : Type*} [Fintype R] [DecidableEq R] [Fintype W]
  [Fintype U] [Fintype V]

theorem independent_rows (a : U ≃ (R → W)) (b : V ≃ (R → W))
    (h : R → W → W → ℝ) :
    (𝔼 u, 𝔼 v, ∏ i, h i (a u i) (b v i)) =
      ∏ i, 𝔼 r, 𝔼 t, h i r t := by
  have hv (u : U) :
      (𝔼 v, ∏ i, h i (a u i) (b v i)) = ∏ i, 𝔼 t, h i (a u i) t := by
    rw [← mean_pi (fun i => h i (a u i))]
    exact Fintype.expect_equiv b _ _ fun _ => rfl
  simp_rw [hv]
  rw [← mean_pi (fun i r => 𝔼 t, h i r t)]
  exact Fintype.expect_equiv a _ _ fun _ => rfl

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [AddCommGroup W] [AddCommGroup U] [AddCommGroup V]

/-- The row selections of the two shifted images are both bijective. -/
structure Columns (A : (I → W) ≃+ (J → W)) (j : R ↪ J)
    (p : U →+ (I → W)) (q : V →+ (I → W)) : Prop where
  separate : Separate p q
  first : Function.Bijective (fun u i => A (p u) (j i))
  second : Function.Bijective (fun v i => A (q v) (j i))

/-- The independent product upper bound after discarding unselected rows. -/
theorem mixed_product {A : (I → W) ≃+ (J → W)} (b : J → W)
    {f : I → W → ℂ} (hf : ∀ i, Disk (f i))
    {g : J → W → ℂ} (hg : ∀ i, Disk (g i))
    {p : U →+ (I → W)} {q : V →+ (I → W)} {j : R ↪ J}
    (hc : Columns A j p q) :
    mixed A b f g ^ 4 ≤ ∏ i, moment (g (j i)) := by
  let a := Equiv.ofBijective _ hc.first
  let d := Equiv.ofBijective _ hc.second
  refine (mixed_cs A b hf g hc.separate).trans ?_
  refine LE.le.trans ?_ (independent_rows a d (fun i => row (g (j i)))).le
  refine expect_le_expect fun u _ => expect_le_expect fun v _ => ?_
  let h := fun l => row (g l) (A (p u) l) (A (q v) l)
  have hs : (∏ l, h l) ≤ ∏ l ∈ univ.map j, h l :=
    prod_le_prod_of_subset_of_le_one₀ (subset_univ _)
      (fun _ _ => row_nonneg _ _ _) (fun l _ _ => row_le (hg l) _ _)
  rw [prod_map] at hs
  exact hs

end
end PhasePrices.Mixed
