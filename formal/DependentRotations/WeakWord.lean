import DependentRotations.WeakRepeat

/-!
# The word law at a fixed total length

All draws spelling the same original word are grouped here. For an
outside-first representation the grouping preserves the mean adjoint.
-/

noncomputable section
namespace DependentRotations.Mixing

variable {α U V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def wordOp (T : List α → E ≃ₗᵢ[ℝ] E) (n : ℕ) (u : Fin n → α) : E ≃ₗᵢ[ℝ] E :=
  T (List.ofFn u)

def blockOp (T : List α → E ≃ₗᵢ[ℝ] E) (b j : ℕ) := wordOp T (b * j)

def OutsideFirst (T : List α → E ≃ₗᵢ[ℝ] E) : Prop :=
  ∀ v w, T (v ++ w) = (T w).trans (T v)

variable {T : List α → E ≃ₗᵢ[ℝ] E}

theorem OutsideFirst.assemble_op (hT : OutsideFirst T)
    {F : U → List α} {G : V → List α}
    {S : U → E ≃ₗᵢ[ℝ] E} {B : V → E ≃ₗᵢ[ℝ] E}
    (hF : ∀ a, T (F a) = S a) (hG : ∀ a, T (G a) = B a)
    (k : ℕ) (a : (Fin k → U) × V) :
    T (assemble F G k a) = pairOp (tupleOp S k) B a := by
  induction k with
  | zero =>
    rw [assemble, hG]
    ext x
    rfl
  | succ k ih =>
    rw [assemble, hT, hF, ih]
    ext x
    rfl

theorem OutsideFirst.mixed_op (hT : OutsideFirst T) (b N k t : ℕ)
    (a : (Fin k → Split (BlockWord α b) N) × (Fin t → α)) :
    T (mixedWord b N k t a) = mixedOp (blockOp T b) (wordOp T t) N k a := by
  refine hT.assemble_op (F := splitWord b N) (G := List.ofFn) ?_ (fun _ => rfl) k a
  intro u
  exact hT _ _

variable [Fintype α] {p : List α → ℝ} {C : ℝ}

/-- An explicit probability law on the original words. -/
def cutLaw (p : List α → ℝ) (b k m : ℕ) : (Fin m → α) → ℝ :=
  marginal (wordMass
    (mixedWeight (blockWeight p b) (marginal p (m % (b*k))) (m / (b*k)) k)
    (mixedWord b (m / (b*k)) k (m % (b*k)))) m

theorem WordSource.compare (h : WordSource p C) (b k m : ℕ)
    (hN : 0 < m / (b*k)) :
    Weights (cutLaw p b k m) ∧ ∀ w : Fin m → α,
      (C^(2*k))⁻¹ * marginal p m w ≤ cutLaw p b k m w ∧
      cutLaw p b k m w ≤ C^(2*k) * marginal p m w := by
  have hs := h.fixed_length b k m hN
  refine ⟨hs.weights.push _ hs.length, ?_⟩
  intro w
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one h.one_le
  rw [inv_mul_le_iff₀ (pow_pos hc _)]
  exact ⟨hs.more _ List.length_ofFn, hs.less _ List.length_ofFn⟩

theorem WordSource.cutLaw_op (h : WordSource p C) (hT : OutsideFirst T)
    (b k m : ℕ) (hN : 0 < m / (b*k)) (x : E) :
    adjMean (cutLaw p b k m) (wordOp T m) x =
      adjMean (mixedWeight (blockWeight p b) (marginal p (m % (b*k))) (m / (b*k)) k)
        (mixedOp (blockOp T b) (wordOp T (m % (b*k))) (m / (b*k)) k) x := by
  have hs := h.fixed_length b k m hN
  have he := wordMass_sum
    (mixedWeight (blockWeight p b) (marginal p (m % (b*k))) (m / (b*k)) k)
    _ hs.length (fun w => (T w).symm x)
  simp only [hT.mixed_op] at he
  exact he

end DependentRotations.Mixing
