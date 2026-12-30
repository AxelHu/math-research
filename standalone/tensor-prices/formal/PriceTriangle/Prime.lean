module
public import PriceTriangle.Attainment
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Exact optimum over a prime field

We fix the standard faithful additive character. The binary case uses
a circle square root for the local correction.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open Finset Module

theorem binary_refinement :
    ∃ q : ZMod 2 → Circle, ∀ x y,
      ZMod.toCircle (x * y) = (q x)⁻¹ * (q y)⁻¹ * q (x + y) := by
  obtain ⟨t,ht⟩ := Circle.exp_surjective (ZMod.toCircle (1 : ZMod 2))⁻¹
  let d := Circle.exp (t/2)
  have hd : d * d = (ZMod.toCircle (1 : ZMod 2))⁻¹ := by
    unfold d
    rw [← Circle.exp_add,add_halves,ht]
  refine ⟨fun z => if z = 0 then 1 else d, ?_⟩
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  intro x y
  rw [← mul_inv,eq_inv_mul_iff_mul_eq]
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide,hd]

/-- A quadratic correction for every prime, including 2. -/
theorem prime_refinement (p : ℕ) [Fact p.Prime] :
    ∃ q : ZMod p → Circle, ∀ x y,
      ZMod.toCircle (x * y) = (q x)⁻¹ * (q y)⁻¹ * q (x + y) := by
  by_cases hp : p = 2
  · subst p
    exact binary_refinement
  have h : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    exact (Nat.prime_two.eq_one_or_self_of_dvd p hd).elim (Fact.out : p.Prime).ne_one hp
  refine ⟨fun x => ZMod.toCircle (x^2/2), ?_⟩
  intro x y
  rw [← mul_inv,eq_inv_mul_iff_mul_eq,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  congr 1
  apply mul_right_cancel₀ h
  rw [add_mul,add_mul,div_mul_cancel₀ _ h,div_mul_cancel₀ _ h,div_mul_cancel₀ _ h]
  ring

/-- Cost set for the finite incidence relaxation. Incidences need only
satisfy the per-reading covering bound. They need not be induced by a
planar configuration. Thus the lower bound also holds for real cuts.
The matching construction may use any prescribed three nonnegative
masses summing to κ, as in `blocks_exact`. -/
def incidenceCosts (p n r : ℕ) [Fact p.Prime] (κ : ℝ) : Set ℝ :=
  let K := ZMod p
  let V := Fin n → Fin r → K × K
  { t | ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I)
      (a b : I → Dual K V) (g : I → K → Circle) (u v w : V → Circle)
      (A B C : Incidence I J),
      (∀ x y, productPhase (Fin n) (productPhase (Fin r)
        (elementary (ZMod.toCircle (N := p)))) x y = factors a b g u v w x y) ∧
      (∀ i, κ ≤ A.load i + B.load i + C.load i) ∧
      t = (A.price K b + B.price K a + C.price K (a-b)) * Real.log p }

/-- Exact optimum with arbitrary joint readings in the incidence model. -/
theorem incidence_optimum (p n r : ℕ) [Fact p.Prime] (κ : ℝ) (hk : 0 ≤ κ) :
    IsLeast (incidenceCosts p n r κ) ((n : ℝ) * r * κ * Real.log p) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  constructor
  · obtain ⟨q,hq⟩ := prime_refinement p
    obtain ⟨u,v,hf,hc⟩ := blocks_exact (Fin n) (Fin r) ZMod.toCircle q
      ZMod.toCircle.map_add_eq_mul ZMod.injective_toCircle hq
      κ 0 0 κ hk le_rfl le_rfl (by simp) p hp
    refine ⟨Fin n × Fin r, Unit, inferInstance, inferInstance, inferInstance,
      leftEntry _ _, rightEntry _ _, fun _ => q, u, v, fun _ => 1,
      Incidence.together _ κ hk, Incidence.together _ 0 le_rfl, Incidence.together _ 0 le_rfl,
      hf, ?_, ?_⟩
    · intro i
      simp [Incidence.together_load]
    simpa only [Fintype.card_fin] using hc.symm
  · rintro t ⟨I,J,fi,fj,di,a,b,g,u,v,w,A,B,C,hf,he,rfl⟩
    simpa only [Fintype.card_fin] using
      blocks_price (K := ZMod p) (G := Circle) (I := I) (J := J) (Fin n) (Fin r)
        (ZMod.toCircle (N := p)) (ZMod.toCircle (N := p)).map_add_eq_mul
        ZMod.injective_toCircle a b g u v w hf A B C κ he p hp

end PhasePrices.Triangle
