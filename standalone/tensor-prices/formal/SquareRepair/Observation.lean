module
public import SquareRepair.Mixture

/-!
# Affine observations under an independent law

The individual contributions need not be linear. Only the matrix of
their two-point differences is required to have independent columns.
-/

@[expose] public section

namespace PhasePrices.SquareRepair
noncomputable section
open Finset Module

variable {K I J : Type*} [Field K] [Fintype I] {X : I → Type*}

/-- Matrix of the changes in observations under the selected pairs. -/
def slope (f : (i : I) → X i → J → K) (u v : (i : I) → X i) :
    (I → K) →ₗ[K] (J → K) where
  toFun x := ∑ i, x i • (f i (v i) - f i (u i))
  map_add' x y := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul,
    RingHom.id_apply, smul_sum]

variable [DecidableEq I]

/-- Extend the active vector by zero. -/
def embed (S : Finset I) : (S → K) →ₗ[K] (I → K) :=
  LinearMap.pi fun i => if hi : i ∈ S then LinearMap.proj ⟨i,hi⟩ else 0

omit [Fintype I] in
lemma embed_apply (S : Finset I) (x : S → K) (i : I) :
    embed S x i = if hi : i ∈ S then x ⟨i,hi⟩ else 0 := by
  unfold embed
  by_cases h : i ∈ S <;> simp [h]

omit [Fintype I] in
lemma embed_inj (S : Finset I) : Function.Injective (embed (K := K) S) := by
  intro x y he
  funext i
  simpa [embed_apply, i.property] using congrFun he i.val

lemma aff_ramp (f : (i : I) → X i → J → K) (u v : (i : I) → X i) (S : Finset I)
    (b : S → Bool) (y : (i : {i // i ∉ S}) → X i) :
    (∑ i, f i (combine S (fun i => if b i then v i else u i) y i)) =
      (∑ i, f i (combine S (fun i => u i) y i)) + slope f u v (embed S (bits b)) := by
  change _ = _ + ∑ i, embed S (bits b) i • (f i (v i) - f i (u i))
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · cases hb : b ⟨i,hi⟩ <;> simp [combine, embed_apply, bits, hi, hb]
  · simp [combine, embed_apply, hi]

variable [Fintype J] [DecidableEq K]

def pointTest (z w : J → K) : ℝ := ∏ j, test (z j) (w j)

lemma test_translate (z d w : J → K) :
    pointTest z (d + w) = pointTest (z - d) w := by
  apply prod_congr rfl
  intro j _
  simp [test, eq_sub_iff_add_eq, add_comm]

lemma active_moment (f : (i : I) → X i → J → K) (u v : (i : I) → X i)
    (h : Function.Injective (slope f u v)) (S : Finset I)
    (y : (i : {i // i ∉ S}) → X i) (z : J → K) :
    (∑ b : S → Bool, pointTest z
      (∑ i, f i (combine S (fun i => if b i then v i else u i) y i))) ≤ (3 / 2 : ℝ) ^ S.card := by
  simp only [aff_ramp, test_translate]
  let M := (slope f u v).comp (embed S)
  have hin : Function.Injective M := h.comp (embed_inj S)
  rw [← Fintype.card_coe]
  exact cube_moment M hin _

/-- Product law inverse-moment bound, uniform in the affine offset. -/
theorem product_moment [∀ i, Fintype (X i)] (f : (i : I) → X i → J → K)
    (u v : (i : I) → X i) (h : Function.Injective (slope f u v))
    (s : I → ℝ) (P : (i : I) → X i → ℝ) (z : J → K)
    (hp : ∀ i y, 0 ≤ P i y) (hP : ∀ i, ∑ y, P i y = 1)
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ P i (u i))
    (hv : ∀ i, s i ≤ P i (v i)) (hne : ∀ i, u i ≠ v i) :
    (∑ y : (i : I) → X i, (∏ i, P i (y i)) * pointTest z (∑ i, f i (y i))) ≤ ∏ i, (1 - s i / 2) := by
  classical
  refine (mixture_bound u v s P (fun y => pointTest z (∑ i, f i (y i))) (3 / 2)
    hp hP hs hu hv hne (fun S y => active_moment f u v h S y z)).trans_eq ?_
  refine prod_congr rfl fun i _ => ?_
  ring

end
end PhasePrices.SquareRepair
