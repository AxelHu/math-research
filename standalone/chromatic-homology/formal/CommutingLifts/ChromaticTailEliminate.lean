module
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Unimodular elimination and one cyclic last coordinate
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticTail

open Finset
open scoped Classical

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Replace the last basis element by itself plus a specified linear
combination of earlier ones. Reduce the last coefficient modulo an ideal. -/
def eliminate (b : Fin n → R) (J : Ideal R) :
    (Fin (n+1) → R) →ₗ[R] ((Fin n → R) × (R ⧸ J)) where
  toFun w := (fun i => w i.castSucc - w (Fin.last n) * b i,
    Ideal.Quotient.mk J (w (Fin.last n)))
  map_add' u v := by
    ext i
    · simp [add_mul, add_sub_add_comm]
    · simp
  map_smul' a u := by
    ext i
    · simp [mul_sub, mul_assoc]
    · simp [Algebra.smul_def]

lemma eliminate_onto (b : Fin n → R) (J : Ideal R) :
    Function.Surjective (eliminate b J) := by
  rintro ⟨f, s⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective s
  refine ⟨Fin.snoc (α := fun _ => R) (fun i => f i + c*b i) c, ?_⟩
  ext i
  · simp [eliminate]
  · simp [eliminate]

lemma eliminate_zero (b : Fin n → R) (J : Ideal R) (w : Fin (n+1) → R) :
    eliminate b J w = 0 ↔
      (∀ i : Fin n, w i.castSucc = w (Fin.last n) * b i) ∧ w (Fin.last n) ∈ J := by
  simp [eliminate, Prod.mk_eq_zero, funext_iff, sub_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

lemma eliminate_principal (b : Fin n → R) (w u : Fin (n+1) → R) (a : R)
    (hl : u (Fin.last n) = a) (hp : ∀ i : Fin n, u i.castSucc = a * b i) :
    eliminate b (Ideal.span {a}) w = 0 ↔ ∃ c : R, w = c • u := by
  rw [eliminate_zero, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨hw, c, hc⟩
    refine ⟨c, ?_⟩
    funext i
    cases i using Fin.lastCases with
    | last => rw [Pi.smul_apply, hl, hc, smul_eq_mul, mul_comm]
    | cast i => rw [Pi.smul_apply, hp, hw, hc, mul_comm a c, smul_eq_mul, mul_assoc]
  · rintro ⟨c, rfl⟩
    simp only [Pi.smul_apply, hl, hp, smul_eq_mul, mul_assoc]
    exact ⟨fun _ => trivial, dvd_mul_left _ _⟩

end ChromaticTail

end
end CommutingLifts
