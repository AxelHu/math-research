module
public import PriceTriangle.Copies

/-!
# Elementary blocks

Here each original letter has two scalar entries in each of r planes,
and the phase is the character of the sum of the products of the first
entry at A with the second entry at B. No odd-characteristic assumption
is needed.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open Finset Module

variable {K G : Type*} [Field K] [CommGroup G]

/-- The elementary alternating form over an arbitrary field. -/
def plane (K : Type*) [Field K] : (K × K) →ₗ[K] Dual K (K × K) :=
  LinearMap.mk₂ K (fun x y => x.1 * y.2 - x.2 * y.1)
    (by intros; simp only [Prod.fst_add,Prod.snd_add]; ring)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring)
    (by intros; simp only [Prod.fst_add,Prod.snd_add]; ring)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring)

theorem plane_injective : Function.Injective (plane K) := by
  intro x y h
  apply Prod.ext
  · simpa [plane] using LinearMap.ext_iff.mp h (0,1)
  · simpa [plane] using LinearMap.ext_iff.mp h (1,0)

theorem plane_rank : finrank K (plane K).range = 2 := by
  rw [LinearMap.finrank_range_of_inj plane_injective,finrank_prod]
  simp

/-- Phase of a single elementary summand. -/
def elementary (χ : K → G) (x y : K × K) : G := χ (x.1 * y.2)

theorem elementary_defect (χ : K → G) (hadd : ∀ u v, χ (u + v) = χ u * χ v)
    (x y : K × K) : defect (elementary χ) x y = χ (plane K x y) := by
  apply div_eq_iff_eq_mul.mpr
  simp only [elementary,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_mul,plane,LinearMap.mk₂_apply]
  rw [← mul_assoc,← mul_assoc,← hadd (_ - _) _,mul_comm y.1 x.2,sub_add_cancel]

theorem block_defect (R : Type*) [Fintype R] (χ : K → G)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v) (x y : R → K × K) :
    defect (productPhase R (elementary χ)) x y = χ (copies R (plane K) x y) := by
  rw [defect_product]
  simp_rw [elementary_defect χ hadd]
  change _ = χ (∑ i, plane K (x i) (y i))
  classical
  induction (univ : Finset R) using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty]
    exact mul_left_cancel (a := χ 0) (by rw [mul_one,← hadd,zero_add])
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,hadd,ih]

variable (N R : Type*) [Fintype N] [Fintype R]

/-- The lower bound for n copies of r planes.
All mixed readings and all auxiliary locations are shared freely. -/
theorem blocks_price {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (χ : K → G) (hadd : ∀ u v, χ (u + v) = χ u * χ v) (hinj : Function.Injective χ)
    (a b : I → Dual K (N → R → K × K)) (g : I → K → G)
    (u v w : (N → R → K × K) → G)
    (hcert : ∀ x y, productPhase N (productPhase R (elementary χ)) x y =
      factors a b g u v w x y)
    (A B C : Incidence I J) (κ : ℝ)
    (cover : ∀ i, κ ≤ A.load i + B.load i + C.load i)
    (p : ℝ) (hp : 1 ≤ p) :
    (Fintype.card N : ℝ) * Fintype.card R * κ * Real.log p ≤
      (A.price K b + B.price K a + C.price K (a-b)) * Real.log p := by
  have hr : finrank K (copies R (plane K)).range = 2 * Fintype.card R := by
    rw [copies_rank,plane_rank,mul_comm]
  exact copies_price N (copies R (plane K)) _ χ hadd hinj (block_defect R χ hadd)
    _ hr a b g u v w hcert A B C κ cover p _ hp le_rfl

/-- One scalar reading per plane. -/
def leftEntry (i : N × R) : Dual K (N → R → K × K) where
  toFun x := (x i.1 i.2).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rightEntry (i : N × R) : Dual K (N → R → K × K) where
  toFun y := (y i.1 i.2).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A refinement of the symmetric cocycle gives an explicit factorization
on the nr mixed readings with only the two axis terms left over. -/
theorem block_factorization (χ q : K → G)
    (hq : ∀ x y, χ (x*y) = (q x)⁻¹ * (q y)⁻¹ * q (x+y))
    (x y : N → R → K × K) :
    productPhase N (productPhase R (elementary χ)) x y =
      factors (leftEntry N R) (rightEntry N R) (fun _ => q)
        (fun z => ∏ i, (q (leftEntry N R i z))⁻¹)
        (fun z => ∏ i, (q (rightEntry N R i z))⁻¹) (fun _ => 1) x y := by
  simp only [productPhase,elementary,hq,factors,mul_one,← prod_mul_distrib]
  rw [Fintype.prod_prod_type]
  rfl

end PhasePrices.Triangle
