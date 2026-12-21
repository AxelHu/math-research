import CayleyGame.Normalization
import CayleyGame.Padding

/-! # Evaluating the trace on an alternating input list -/

noncomputable section

namespace CayleyGame

open Multiplicative

variable {X : Type*}

lemma read_additive (f : X → Multiplicative ℤ) (w : List X) :
    toAdd (read f true w) = alternating (fun x => toAdd (f x)) w ∧
      toAdd (read f false w) = -alternating (fun x => toAdd (f x)) w := by
  induction w with
  | nil => simp [read, alternating]
  | cons x w ih =>
    simp [read, alternating, ih.1, ih.2, sub_eq_add_neg]
    ring

variable (D : Type*) [Group D] [Fintype D] [MulAction D X]

/-- Dual of the row trace. A row with stabilizer of order h
contributes h times the sum of f over its distinct translates. -/
def orbitSum (f : X → ℤ) (x : X) : ℤ := ∑ u : D, f (u • x)

lemma orbitSum_smul (f : X → ℤ) (x : X) (v : D) :
    orbitSum D f (v • x) = orbitSum D f x := by
  exact Fintype.sum_equiv (Equiv.mulRight v) _ _ (fun u => by simp [mul_smul])

lemma coefficients {φ : X → FreeGroup X} {c : Abelianization (FreeGroup X)} {k : ℕ}
    (h : ∀ x, Abelianization.of (φ x) = trace D FreeGroup.of x ^ k * c)
    (f : X → ℤ) (b : X) :
    ∃ a : ℤ, ∀ x, toAdd (FreeGroup.lift (fun y => ofAdd (f y - f b)) (φ x)) =
      (k : ℤ) * orbitSum D f x + a := by
  let t := FreeGroup.lift (fun y => ofAdd (f y - f b))
  let q := Abelianization.lift t
  refine ⟨toAdd (q c) - (k : ℤ) * (Fintype.card D : ℤ) * f b, ?_⟩
  intro x
  change toAdd (t (φ x)) = _
  rw [← Abelianization.lift_apply_of, h, map_mul, map_pow, toAdd_mul, toAdd_pow]
  unfold trace orbitSum q
  rw [map_prod, toAdd_prod]
  simp only [Abelianization.lift_apply_of, t, FreeGroup.lift_apply_of, toAdd_ofAdd,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem evaluate {φ : X → FreeGroup X} {c : Abelianization (FreeGroup X)} {k : ℕ}
    (h : ∀ x, Abelianization.of (φ x) = trace D FreeGroup.of x ^ k * c)
    {w : List X} (hw : Even w.length) (f : X → ℤ) (b : X) :
    toAdd (FreeGroup.lift (fun y => ofAdd (f y - f b)) (read φ true w)) =
      (k : ℤ) * alternating (orbitSum D f) w := by
  obtain ⟨a, ha⟩ := coefficients D h f b
  rw [read_map, (read_additive _ _).1]
  simp only [ha]
  exact alternating_affine _ _ _ w hw

end CayleyGame
