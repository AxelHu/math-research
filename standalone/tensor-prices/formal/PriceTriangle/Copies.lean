module
public import PriceTriangle.Incidence

/-!
# Arbitrarily many copies, including a radical

The weighted incidence bound applies directly to any joint factorization
of the product phase. The coefficient maps can mix all the copies.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open Finset Module

variable {K V G I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [CommGroup G]

/-- Direct sum of a bilinear form over a finite set of copies. -/
def copies (N : Type*) [Fintype N] (Ω : V →ₗ[K] Dual K V) :
    (N → V) →ₗ[K] Dual K (N → V) :=
  LinearMap.mk₂ K (fun x y => ∑ i, Ω (x i) (y i))
    (by intros; simp [sum_add_distrib])
    (by intros; simp [mul_sum])
    (by intros; simp [sum_add_distrib])
    (by intros; simp [mul_sum])

variable (N : Type*) [Fintype N] (Ω : V →ₗ[K] Dual K V)

theorem mem_copies_ker (x : N → V) :
    x ∈ (copies N Ω).ker ↔ ∀ i, x i ∈ Ω.ker := by
  classical
  constructor
  · intro hx i
    rw [LinearMap.mem_ker] at hx ⊢
    apply LinearMap.ext
    intro v
    have h := LinearMap.ext_iff.mp hx (Pi.single i v)
    simpa [copies,Pi.single_apply,apply_ite] using h
  · intro hx
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro v
    change (∑ i, Ω (x i) (v i)) = 0
    exact sum_eq_zero fun i _ => LinearMap.ext_iff.mp (LinearMap.mem_ker.mp (hx i)) (v i)

def copiesKerEquiv : (copies N Ω).ker ≃ₗ[K] (N → Ω.ker) where
  toFun x i := ⟨x.val i, (mem_copies_ker N Ω x.val).mp x.property i⟩
  invFun y := ⟨fun i => (y i).val, (mem_copies_ker N Ω _).mpr fun i => (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem copies_rank [FiniteDimensional K V] :
    finrank K (copies N Ω).range = Fintype.card N * finrank K Ω.range := by
  have h := (copies N Ω).finrank_range_add_finrank_ker
  rw [(copiesKerEquiv N Ω).finrank_eq,finrank_pi_fintype,finrank_pi_fintype] at h
  simp only [sum_const,card_univ,smul_eq_mul] at h
  rw [← Ω.finrank_range_add_finrank_ker,mul_add] at h
  exact Nat.add_right_cancel h

/-- Commutator after dividing out the values on both axes. -/
def defect (φ : V → V → G) (x y : V) : G :=
  (φ x y * φ y 0 * φ 0 x) / (φ y x * φ x 0 * φ 0 y)

def productPhase (φ : V → V → G) (x y : N → V) : G := ∏ i, φ (x i) (y i)

theorem defect_product (φ : V → V → G) (x y : N → V) :
    defect (productPhase N φ) x y = ∏ i, defect φ (x i) (y i) := by
  simp only [defect,productPhase,Pi.zero_apply,prod_div_distrib,prod_mul_distrib]

theorem detect_product (φ : V → V → G) (χ : K → G)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v) (hinj : Function.Injective χ)
    (hφ : ∀ x y, defect φ x y = χ (Ω x y)) :
    ∀ x y, Balanced (productPhase N φ) x y → copies N Ω x y = 0 := by
  have hzero : χ 0 = 1 := by
    have h := hadd 0 0
    rw [zero_add] at h
    exact mul_left_cancel (by rw [mul_one]; exact h : χ 0 * 1 = χ 0 * χ 0) |>.symm
  have hsum (d : N → K) (s : Finset N) : χ (∑ i ∈ s, d i) = ∏ i ∈ s, χ (d i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,hadd,ih]
  intro x y hxy
  apply hinj
  change χ (∑ i, Ω (x i) (y i)) = χ 0
  rw [hsum,hzero]
  simp_rw [← hφ]
  rw [← defect_product,defect,div_eq_one]
  exact hxy

variable [FiniteDimensional K V] [Fintype I] [DecidableEq I] [Fintype J]

/-- The sharp lower bound for a joint certificate of a tensor power.
The hypotheses on φ only specify the commutator of the normalized phase.
Take N = Fin n, χ a faithful additive character, and p the field size.
The last hypothesis is the lower bound obtained by counting the ranks
on cuts splitting the three vertices. -/
theorem copies_price (φ : V → V → G) (χ : K → G)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v) (hinj : Function.Injective χ)
    (hφ : ∀ x y, defect φ x y = χ (Ω x y))
    (r : ℕ) (hr : finrank K Ω.range = 2 * r)
    (a b : I → Dual K (N → V)) (g : I → K → G) (u v w : (N → V) → G)
    (hcert : ∀ x y, productPhase N φ x y = factors a b g u v w x y)
    (A B C : Incidence I J) (κ : ℝ)
    (cover : ∀ i, κ ≤ A.load i + B.load i + C.load i)
    (p cost : ℝ) (hp : 1 ≤ p)
    (paid : (A.price K b + B.price K a + C.price K (a-b)) * Real.log p ≤ cost) :
    (Fintype.card N : ℝ) * r * κ * Real.log p ≤ cost := by
  have hd := detect_product N Ω φ χ hadd hinj hφ
  rw [show productPhase N φ = factors a b g u v w from funext fun x => funext (hcert x)] at hd
  have h := incidence_bound (copies N Ω) a b g u v w hd A B C κ cover
  rw [copies_rank,hr,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h
  apply le_trans _ paid
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hp)
  linarith only [h]

end PhasePrices.Triangle
