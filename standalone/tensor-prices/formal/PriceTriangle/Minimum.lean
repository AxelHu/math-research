module
public import PriceTriangle.CutPrice

/-!
# Exact optimization of the integrated rank increment

Sites are arbitrary affine combinations, including points outside
the triangle. The coefficient maps and the scalar factors are free
to mix all copies. A minimizer of the geometric distance sum gives
an optimal joint realization.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle.Projection
open MeasureTheory Module

variable {Θ I K V G : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
  [Fintype I] [Field K] [AddCommGroup V] [Module K V] [CommGroup G]
  (A B C : Projection μ)

/-- Distance sum above the half perimeter at barycentric coordinates. -/
def distanceGap (x y z : ℝ) : ℝ :=
  gap μ A.val B.val C.val (A.affine B C x y z).val

/-- Minimum over the closed triangle. -/
def Minimizes (κ : ℝ) : Prop :=
  (∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z=1 ∧ A.distanceGap B C x y z = κ) ∧
  (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z=1 → κ ≤ A.distanceGap B C x y z)

/-- Each reading site is an arbitrary affine combination of the vertices. -/
def Placed (S : I → Projection μ) : Prop :=
  ∀ i, ∃ u v w : ℝ, u+v+w=1 ∧ S i = A.affine B C u v w

/-- A general lower bound, valid for any form representing the defect. -/
theorem rank_lower [FiniteDimensional K V] (N : Type*) [Fintype N]
    (κ : ℝ) (hm : A.Minimizes B C κ) (S : I → Projection μ) (hS : A.Placed B C S)
    (Ω : V →ₗ[K] Dual K V) (φ : V → V → G) (χ : K → G)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v) (hinj : Function.Injective χ)
    (hφ : ∀ x y, defect φ x y = χ (Ω x y))
    (r : ℕ) (hr : finrank K Ω.range = 2 * r)
    (a b : I → Dual K (N → V)) (g : I → K → G) (u v w : (N → V) → G)
    (hcert : ∀ x y, productPhase N φ x y = factors a b g u v w x y)
    (p : ℝ) (hp : 1 ≤ p) :
    (Fintype.card N : ℝ) * r * κ * Real.log p ≤ A.cutPrice B C S a b * Real.log p := by
  classical
  apply copies_price N Ω φ χ hadd hinj hφ r hr a b g u v w hcert
    (A.events B C S).grouped (B.events C A S).grouped (C.events A B S).grouped κ _ p _ hp
  · rw [Events.grouped_price,Events.grouped_price,Events.grouped_price]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (A.exterior_nonneg B C S K (fun i => (a i,b i)))) (Real.log_nonneg hp)
  intro i
  obtain ⟨x,y,z,hs,hz⟩ := hS i
  rw [load,load,load,hz]
  exact charge_floor A.integrable B.integrable C.integrable κ hm.2 hs

theorem rank_upper (a b : I → Dual K V)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z=1) :
    A.cutPrice B C (fun _ => A.affine B C x y z) a b ≤
      (Fintype.card I : ℝ) * A.distanceGap B C x y z := by
  let P := A.affine B C x y z
  have aux (P₁ P₂ P₃ : Projection μ) (v : I → Dual K V) :
      P₁.singletonCost P₂ P₃ (fun _ => P) K v ≤
        (Fintype.card I : ℝ) * lines μ P₁.val P₂.val P₃.val P.val := by
    rw [single_site,mul_comm _ (lines _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (finrank_range_le_card (R := K) v))
      (lines_nonneg _ _ _ _ _)
  rw [cutPrice,exterior_zero A B C _ _ hx hy hz hs,add_zero]
  have he : A.distanceGap B C x y z =
      lines μ A.val B.val C.val P.val + lines μ B.val C.val A.val P.val +
      lines μ C.val A.val B.val P.val :=
    (charge_exact A.integrable B.integrable C.integrable hx hy hz hs).symm
  rw [he,mul_add,mul_add]
  exact add_le_add (add_le_add (aux A B C b) (aux B C A a)) (aux C A B (a-b))

/-- All integrated prices of joint realizations of n copies of r
elementary planes. The three original factors are free. -/
def costs (p n r : ℕ) [Fact p.Prime] : Set ℝ :=
  let K := ZMod p
  let V := Fin n → Fin r → K × K
  { t | ∃ (I : Type) (_ : Fintype I) (a b : I → Dual K V) (g : I → K → Circle)
      (u v w : V → Circle) (S : I → Projection μ),
      (∀ x y, productPhase (Fin n) (productPhase (Fin r)
        (elementary (ZMod.toCircle (N := p)))) x y = factors a b g u v w x y) ∧
      A.Placed B C S ∧ t = A.cutPrice B C S a b * Real.log p }

/-- Sharp optimum using the actual line measure. -/
theorem optimum_of_minimizer (p n r : ℕ) [Fact p.Prime] {κ : ℝ} (hm : A.Minimizes B C κ) :
    IsLeast (A.costs B C p n r) ((n : ℝ) * r * κ * Real.log p) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have lower : (n : ℝ) * r * κ * Real.log p ∈ lowerBounds (A.costs B C p n r) := by
    rintro t ⟨I,fi,a,b,g,u,v,w,S,hf,hs,rfl⟩
    have hr : finrank (ZMod p) (copies (Fin r) (plane (ZMod p))).range = 2 * r := by
      rw [copies_rank,plane_rank,Fintype.card_fin,mul_comm]
    simpa only [Fintype.card_fin] using
      rank_lower (K := ZMod p) (G := Circle) (I := I) A B C (Fin n) κ hm S hs
        (copies (Fin r) (plane (ZMod p))) _ (ZMod.toCircle (N := p))
        (ZMod.toCircle (N := p)).map_add_eq_mul ZMod.injective_toCircle
        (block_defect (Fin r) (ZMod.toCircle (N := p)) ZMod.toCircle.map_add_eq_mul)
        r hr a b g u v w hf p hp
  refine ⟨?_,lower⟩
  obtain ⟨x,y,z,hx,hy,hz,hs,he⟩ := hm.1
  obtain ⟨q,hq⟩ := prime_refinement p
  let a := leftEntry (K := ZMod p) (Fin n) (Fin r)
  let b := rightEntry (K := ZMod p) (Fin n) (Fin r)
  let S := fun _ : Fin n × Fin r => A.affine B C x y z
  have h₁ : A.cutPrice B C S a b * Real.log p ∈ A.costs B C p n r :=
    ⟨Fin n × Fin r, inferInstance, a,b,fun _ => q,_,_,fun _ => 1,S,
      block_factorization (Fin n) (Fin r) ZMod.toCircle q hq,fun _ => ⟨x,y,z,hs,rfl⟩,rfl⟩
  have h₂ : A.cutPrice B C S a b ≤ (n : ℝ) * r * κ := by
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,he]
      using A.rank_upper B C a b hx hy hz hs
  rwa [le_antisymm (lower h₁) (mul_le_mul_of_nonneg_right h₂ (Real.log_nonneg hp))]

end PhasePrices.Triangle.Projection
