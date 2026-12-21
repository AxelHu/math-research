import CompactOrbit.RateGap

/-!
# Row spaces seen through prefixes

The full projected affine map is the observation. Equal prefix readings
allow the same suffix experiment, even when the spellings differ.
-/

noncomputable section
namespace CompactOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Row space of the observation after precomposition by an isomorphism. -/
def pullRow (T : E ≃ₗ[ℝ] E) (Q : Submodule ℝ E) : Submodule ℝ E :=
  (Qᗮ.comap T.toLinearMap)ᗮ

@[simp] theorem pullRow_orth (T : E ≃ₗ[ℝ] E) (Q : Submodule ℝ E) (x : E) :
    x ∈ (pullRow T Q)ᗮ ↔ T x ∈ Qᗮ := by
  rw [pullRow, Submodule.orthogonal_orthogonal]
  rfl

@[simp] theorem pullRow_one (Q : Submodule ℝ E) :
    pullRow (1 : E ≃ₗ[ℝ] E) Q = Q := by
  rw [pullRow]
  change Qᗮᗮ = Q
  exact Q.orthogonal_orthogonal

theorem pullRow_mul (T U : E ≃ₗ[ℝ] E) (Q : Submodule ℝ E) :
    pullRow (T * U) Q = pullRow U (pullRow T Q) := by
  have h : (pullRow (T * U) Q)ᗮ = (pullRow U (pullRow T Q))ᗮ := by
    ext x
    simp only [pullRow_orth, LinearEquiv.mul_apply]
  simpa only [Submodule.orthogonal_orthogonal] using
    congrArg (fun P : Submodule ℝ E => Pᗮ) h

theorem pullRow_injective (T : E ≃ₗ[ℝ] E) : Function.Injective (pullRow T) := by
  intro Q P h
  have h' := congrArg (pullRow T⁻¹) h
  simpa only [← pullRow_mul, mul_inv_cancel, pullRow_one] using h'

namespace Blocks
variable {I : Type*} [Fintype I] (b : Blocks I E)

/-- Linear part of the word, in the outside-in convention. -/
def wordLinear : ∀ n : ℕ, LetterWord I n → E ≃ₗ[ℝ] E
  | 0, _ => 1
  | n+1, u => b.linear (u 0) * wordLinear n (Fin.tail u)

omit [FiniteDimensional ℝ E] in
theorem wordLinear_join (n : ℕ) (i : I) (u : LetterWord I n) :
    b.wordLinear (n+1) (joinLetter i u) = b.linear i * b.wordLinear n u := by
  simp only [wordLinear, joinLetter, Fin.cons_zero, Fin.tail_cons]

omit [FiniteDimensional ℝ E] in
theorem word_difference (n : ℕ) (u : LetterWord I n) (x y : E) :
    b.word n u x - b.word n u y = b.wordLinear n u (x-y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change b.linear (u 0) (b.word n (Fin.tail u) x) + b.shift (u 0) -
      (b.linear (u 0) (b.word n (Fin.tail u) y) + b.shift (u 0)) =
      b.linear (u 0) (b.wordLinear n (Fin.tail u) (x-y))
    rw [add_sub_add_right_eq_sub, ← map_sub, ih]

/-- A sufficient pair of readings for concatenation. -/
theorem prefix_match (Q : Submodule ℝ E) {m : ℕ} (u : LetterWord I m)
    {f g h : E → E}
    (hp : reading Q f = reading Q (b.word m u))
    (hs : reading (pullRow (b.wordLinear m u) Q) g =
      reading (pullRow (b.wordLinear m u) Q) h) :
    reading Q (f ∘ g) = reading Q (b.word m u ∘ h) := by
  funext x
  change Q.starProjection (f (g x)) = Q.starProjection (b.word m u (h x))
  refine (congrFun hp (g x)).trans ?_
  change Q.starProjection (b.word m u (g x)) = Q.starProjection (b.word m u (h x))
  rw [← sub_eq_zero, ← map_sub, Q.starProjection_apply_eq_zero_iff,
    b.word_difference, ← pullRow_orth, ← Submodule.starProjection_apply_eq_zero_iff,
    map_sub, sub_eq_zero]
  exact congrFun hs x

end Blocks
end CompactOrbit
