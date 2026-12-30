module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Local changes of basis and permutation contractions

This file uses coordinate arrays. A local matrix has orthonormal columns
and the same finite input and output alphabet. The state is a finite sum
of pure products, with no orthogonality assumption between the input
words. All quantities here are unnormalized.
-/

open Finset
open scoped ComplexConjugate Classical
namespace PhaseDetection.Tensor

variable {P A I X : Type*}

/-- Matrix entries, indexed by the party, output label and input label. -/
abbrev Matrices (P A : Type*) := P → A → A → ℂ

def Unitary [Fintype A] (U : Matrices P A) : Prop :=
  ∀ j a b, (∑ z, U j z a * conj (U j z b)) = if b = a then 1 else 0

noncomputable def identity : Matrices P A :=
  fun _ z a => if z = a then 1 else 0

theorem unitary_identity [Fintype A] : Unitary (identity : Matrices P A) := by
  intro j a b
  simp [identity, eq_comm]

variable [Fintype P] [Fintype X]

/-- The coefficients of a superposition after the specified local maps. -/
noncomputable def expand (read : P → X → A) (f : X → ℂ) (U : Matrices P A)
    (z : P → A) : ℂ :=
  ∑ x, f x * ∏ j, U j (z j) (read j x)

/-- Equality of coordinate arrays after a product of local unitaries. -/
def Converts [Fintype A] (read : P → X → A) (f g : X → ℂ) : Prop :=
  ∃ U : Matrices P A, Unitary U ∧ expand read f U = expand read g identity

/-- A separate permutation at each party. -/
def wire (σ : P → Equiv.Perm I) (Z : I → P → A) : I → P → A :=
  fun i j => Z (σ j i) j

variable [Fintype I]

noncomputable def contraction [Fintype A] (σ : P → Equiv.Perm I)
    (v : (P → A) → ℂ) : ℂ :=
  ∑ Z : I → P → A, (∏ i, v (Z i)) * conj (∏ i, v (wire σ Z i))

noncomputable def wordProduct (U : Matrices P A) (Z Y : I → P → A) : ℂ :=
  ∏ i, ∏ j, U j (Z i j) (Y i j)

def words (read : P → X → A) (x : I → X) : I → P → A :=
  fun i j => read j (x i)

private theorem product_expand (read : P → X → A) (f : X → ℂ) (U : Matrices P A)
    (Z : I → P → A) :
    (∏ i, expand read f U (Z i)) =
      ∑ x : I → X, (∏ i, f (x i)) * wordProduct U Z (words read x) := by
  unfold expand
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]
  rfl

private theorem wire_product (σ : P → Equiv.Perm I) (U : Matrices P A)
    (Z T : I → P → A) :
    wordProduct U (wire σ Z) T =
      ∏ i, ∏ j, U j (Z i j) (T ((σ j).symm i) j) := by
  unfold wordProduct wire
  rw [prod_comm, prod_comm (s := univ) (t := univ)
    (f := fun i j => U j (Z i j) (T ((σ j).symm i) j))]
  refine prod_congr rfl fun j _ => ?_
  exact Fintype.prod_equiv (σ j) _ _ (fun i => by simp)

variable [Fintype A]

private theorem separate_entries (f : I → P → A → ℂ) :
    (∑ Z : I → P → A, ∏ i, ∏ j, f i j (Z i j)) =
      ∏ i, ∏ j, ∑ a, f i j a := by
  simp_rw [Fintype.prod_sum (κ := fun _ : P => A)]
  rw [Fintype.prod_sum]

/-- Contracting the output labels uses the orthonormality identity
once per party and row. -/
theorem orthogonal_wires (σ : P → Equiv.Perm I) {U : Matrices P A} (hU : Unitary U)
    (S T : I → P → A) :
    (∑ Z : I → P → A, wordProduct U Z S * conj (wordProduct U (wire σ Z) T)) =
      if T = wire σ S then 1 else 0 := by
  calc
    _ = ∑ Z : I → P → A, ∏ i, ∏ j,
           U j (Z i j) (S i j) * conj (U j (Z i j) (T ((σ j).symm i) j)) := by
      refine sum_congr rfl fun Z _ => ?_
      rw [wire_product]
      simp only [wordProduct, map_prod, prod_mul_distrib]
    _ = _ := by
      rw [separate_entries (fun i j z =>
        U j z (S i j) * conj (U j z (T ((σ j).symm i) j)))]
      have ht : (∀ i j, T ((σ j).symm i) j = S i j) ↔ T = wire σ S := by
        constructor
        · intro he
          funext i j
          simpa [wire] using he (σ j i) j
        · rintro rfl i j
          simp [wire]
      unfold Unitary at hU
      simp only [hU, prod_boole, mem_univ, forall_true_left, ht]

private theorem reorder {D E H : Type*} [Fintype D] [Fintype E] [Fintype H]
    (f : D → E → H → ℂ) :
    (∑ d, ∑ e, ∑ h, f d e h) = ∑ e, ∑ h, ∑ d, f d e h := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The combinatorial expression to which arbitrary local unitaries
reduce. All permutation constraints appear together in the condition. -/
noncomputable def matchedSum (read : P → X → A) (f : X → ℂ) (σ : P → Equiv.Perm I) :
    ℂ :=
  ∑ x : I → X, ∑ y : I → X,
    if words read y = wire σ (words read x)
    then (∏ i, f (x i)) * conj (∏ i, f (y i)) else 0

theorem contraction_expand (read : P → X → A) (f : X → ℂ)
    {U : Matrices P A} (hU : Unitary U) (σ : P → Equiv.Perm I) :
    contraction σ (expand read f U) = matchedSum read f σ := by
  unfold contraction matchedSum
  simp_rw [product_expand, map_sum, sum_mul_sum]
  rw [reorder]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have e := orthogonal_wires σ hU (words read x) (words read y)
  let c := (∏ i, f (x i)) * conj (∏ i, f (y i))
  calc
    _ = c * ∑ Z : I → P → A,
        wordProduct U Z (words read x) * conj (wordProduct U (wire σ Z) (words read y)) := by
      rw [mul_sum]
      refine sum_congr rfl fun Z _ => ?_
      rw [map_mul]
      unfold c
      ac_rfl
    _ = _ := by
      rw [e]
      simp [c, mul_ite]

theorem Converts.matchedSum_eq {read : P → X → A} {f g : X → ℂ}
    (h : Converts read f g) (σ : P → Equiv.Perm I) :
    matchedSum read f σ = matchedSum read g σ := by
  obtain ⟨U, hu, he⟩ := h
  rw [← contraction_expand read f hu, he, contraction_expand read g unitary_identity]

end PhaseDetection.Tensor
