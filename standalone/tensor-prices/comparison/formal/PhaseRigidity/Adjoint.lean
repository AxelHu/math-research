module

public import PhaseRigidity.Monomial

@[expose] public section

/-!
# Arbitrary source and target supports

The transfer may initially have an arbitrary nonzero global scalar,
allowing the two input sets to have different sizes. Unitarity gives
the reverse transfer with the reciprocal scalar.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection.Tensor Matrix
open scoped ComplexConjugate Classical

variable {P D X Y : Type*} [Fintype D]

def adjoint (U : Matrices P D) : Matrices P D := fun j a b => conj (U j b a)

theorem adjoint_unitary {U : Matrices P D} (hu : Unitary U) : Unitary (adjoint U) := by
  intro j a b
  let M : Matrix D D ℂ := Matrix.of (U j)
  have h : Mᴴ * M = 1 := by
    ext a b
    rw [Matrix.mul_apply,Matrix.one_apply]
    simpa only [Matrix.conjTranspose_apply,M,Matrix.of_apply,Complex.star_def,mul_comm]
      using hu j b a
  have hh := congrArg (fun m : Matrix D D ℂ => m b a) (mul_eq_one_comm.mp h)
  change (M * Mᴴ) b a = (1 : Matrix D D ℂ) b a at hh
  rw [Matrix.mul_apply, Matrix.one_apply] at hh
  simpa only [Matrix.conjTranspose_apply, M, Matrix.of_apply, Complex.star_def,
    adjoint, starRingEnd_self_apply, mul_comm] using hh

omit [Fintype D] in
theorem adjoint_adjoint (U : Matrices P D) : adjoint (adjoint U) = U := by
  funext j a b
  simp [adjoint]

variable [Fintype P] [Fintype X] [Fintype Y]

def push (U : Matrices P D) (w : (P → D) → ℂ) (b : P → D) :=
  ∑ a, w a * ∏ j, U j (b j) (a j)

theorem push_expand (R : P → X → D) (f : X → ℂ) (U W : Matrices P D) (b : P → D) :
    push W (expand R f U) b =
      ∑ x, f x * ∏ j, ∑ a, W j (b j) a * U j a (R j x) := by
  simp only [push,expand,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.prod_mul_distrib]; ring

theorem push_adjoint (R : P → X → D) (f : X → ℂ) {U : Matrices P D} (hu : Unitary U)
    (b : P → D) : push (adjoint U) (expand R f U) b = expand R f identity b := by
  rw [push_expand]
  have he (x : X) (j : P) : ∑ a, adjoint U j (b j) a * U j a (R j x) =
      identity j (b j) (R j x) := by
    simpa only [adjoint,identity,mul_comm] using hu j (R j x) (b j)
  simp only [he,expand]

theorem push_identity (R : P → X → D) (f : X → ℂ) (W : Matrices P D) (b : P → D) :
    push W (expand R f identity) b = expand R f W b := by
  rw [push_expand]
  simp [expand,identity]

/-- A product of arbitrary local unitaries carries the first array to
a specified scalar multiple of the second array. -/
def Transfer (R : P → X → D) (S : P → Y → D) (f : X → ℂ) (g : Y → ℂ) (c : ℂ) : Prop :=
  ∃ U, Unitary U ∧ ∀ b, expand R f U b = c * expand S g identity b

variable {R : P → X → D} {S : P → Y → D} {f : X → ℂ} {g : Y → ℂ} {c : ℂ}

theorem reverse_transfer {U : Matrices P D} (hu : Unitary U) (hc : c ≠ 0)
    (h : ∀ b, expand R f U b = c * expand S g identity b) (b : P → D) :
    expand S g (adjoint U) b = c⁻¹ * expand R f identity b := by
  rw [← push_adjoint R f hu,← push_identity S g]
  simp only [push,h,mul_assoc,← Finset.mul_sum]
  rw [inv_mul_cancel_left₀ hc]

theorem Transfer.symm (h : Transfer R S f g c) (hc : c ≠ 0) : Transfer S R g f c⁻¹ := by
  obtain ⟨U,hu,he⟩ := h
  exact ⟨adjoint U,adjoint_unitary hu,reverse_transfer hu hc he⟩

end PhaseRigidity
