module
public import CommutingLifts.PlaneTransfer

/-!
# Ordering two matrices modulo a divided commutator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
variable {Q Y Z Y' Z' : Matrix ι ι R} {p : R} {I : Ideal R}

/-- Equality after left multiplication by Q up to an error in pI. -/
def Related (Q : Matrix ι ι R) (p : R) (I : Ideal R) (A B : Matrix ι ι R) : Prop :=
  ∃ E : Matrix ι ι R, (∀ i j, E i j ∈ I) ∧ Q * A = Q * B + p • E

namespace Related

variable {A B D U U' : Matrix ι ι R}

theorem refl (A : Matrix ι ι R) : Related Q p I A A :=
  ⟨0, fun _ _ => I.zero_mem, by simp⟩

theorem trans (h : Related Q p I A B) (g : Related Q p I B D) :
    Related Q p I A D := by
  obtain ⟨E, he, h⟩ := h
  obtain ⟨F, hf, g⟩ := g
  exact ⟨F + E, fun i j => I.add_mem (hf i j) (he i j), by rw [h, g, add_assoc, smul_add]⟩

theorem right (h : Related Q p I A B) (U : Matrix ι ι R) :
    Related Q p I (A * U) (B * U) := by
  obtain ⟨E, he, h⟩ := h
  refine ⟨E * U, ?_, ?_⟩
  · intro i j
    rw [Matrix.mul_apply]
    exact sum_mem fun k _ => Ideal.mul_mem_right _ _ (he i k)
  · rw [← Matrix.mul_assoc, h, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]

theorem left (h : Related Q p I A B) (hU : Q * U = U' * Q) :
    Related Q p I (U * A) (U * B) := by
  obtain ⟨E, he, h⟩ := h
  refine ⟨U' * E, ?_, ?_⟩
  · intro i j
    rw [Matrix.mul_apply]
    exact sum_mem fun k _ => Ideal.mul_mem_left _ _ (he k j)
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc Q U B, hU, Matrix.mul_assoc, h,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]

variable [DecidableEq ι]

theorem move (h : Related Q p I (Y * Z) (Z * Y))
    (hZ : Q * Z = Z' * Q) (b : ℕ) :
    Related Q p I (Y * Z ^ b) (Z ^ b * Y) := by
  induction b with
  | zero => simp only [pow_zero, Matrix.mul_one, Matrix.one_mul]; exact refl _
  | succ b ih =>
    rw [pow_succ']
    have h₁ := h.right (Z ^ b)
    have h₂ := ih.left hZ
    simp only [Matrix.mul_assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂

theorem powers (h : Related Q p I (Y * Z) (Z * Y))
    (hY : Q * Y = Y' * Q) (hZ : Q * Z = Z' * Q) (a b : ℕ) :
    Related Q p I (Y ^ a * Z ^ b) (Z ^ b * Y ^ a) := by
  induction a with
  | zero => simp only [pow_zero, Matrix.mul_one, Matrix.one_mul]; exact refl _
  | succ a ih =>
    rw [pow_succ']
    have h₁ := ih.left hY
    have h₂ := (h.move hZ b).right (Y ^ a)
    simp only [Matrix.mul_assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂

end Related

variable [DecidableEq ι]

theorem move_pow_left (h : Q * Y = Y' * Q) (a : ℕ) :
    Q * Y ^ a = Y' ^ a * Q := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h,
      Matrix.mul_assoc]

def ordered (Y Z : Matrix ι ι R) (a : Exp₂) := Y ^ a.1 * Z ^ a.2

theorem ordered_error (h : Related Q p I (Y * Z) (Z * Y))
    (hY : Q * Y = Y' * Q) (hZ : Q * Z = Z' * Q) (a b : Exp₂) :
    ∃ E : Matrix ι ι R, (∀ i j, E i j ∈ I) ∧
      Q * ordered Y Z (a+b) = ordered Y' Z' a * Q * ordered Y Z b + p • E := by
  have h' := ((h.powers hY hZ b.1 a.2).left (move_pow_left hY a.1)).right (Z ^ b.2)
  obtain ⟨E, he, h'⟩ := h'
  refine ⟨E, he, ?_⟩
  have hu : Q * (Y ^ a.1 * Z ^ a.2) = (Y' ^ a.1 * Z' ^ a.2) * Q := by
    rw [← Matrix.mul_assoc, move_pow_left hY, Matrix.mul_assoc, move_pow_left hZ, Matrix.mul_assoc]
  unfold ordered
  rw [← hu]
  simp only [Prod.fst_add, Prod.snd_add, pow_add, Matrix.mul_assoc] at h' ⊢
  exact h'

end Plane

end
end CommutingLifts
