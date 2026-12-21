import CompactOrbit.Exact

/-!
# A concrete Bernoulli model

Letters can be fixed-length blocks of the original system. All prefix maps
are applied from the outside in, and weights are actual products.
-/

noncomputable section

namespace CompactOrbit

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

structure Blocks (I E : Type*) [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  weight : I → ℝ
  pos : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1
  linear : I → E ≃ₗ[ℝ] E
  shift : I → E
  carrier : Set E
  point : E
  mem : point ∈ carrier
  maps : ∀ i x, x ∈ carrier → linear i x + shift i ∈ carrier
  covers : ∀ x ∈ carrier, ∃ i y, y ∈ carrier ∧ linear i y + shift i = x

abbrev LetterWord (I : Type*) (n : ℕ) := Fin n → I

namespace Blocks

variable (b : Blocks I E)

def step (i : I) (x : E) : E := b.linear i x + b.shift i

def word : ∀ n, LetterWord I n → E → E
  | 0, _ => id
  | n + 1, u => b.step (u 0) ∘ word n (Fin.tail u)

def prob : ∀ n, LetterWord I n → ℝ
  | 0, _ => 1
  | n + 1, u => b.weight (u 0) * prob n (Fin.tail u)

theorem word_mem (n : ℕ) (u : LetterWord I n) (x : E) (hx : x ∈ b.carrier) :
    b.word n u x ∈ b.carrier := by
  induction n with
  | zero => exact hx
  | succ n ih => exact b.maps (u 0) _ (ih (Fin.tail u))

theorem prob_pos (n : ℕ) (u : LetterWord I n) : 0 < b.prob n u := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact mul_pos (b.pos (u 0)) (ih (Fin.tail u))

def joinLetter (i : I) {n : ℕ} (u : LetterWord I n) : LetterWord I (n + 1) :=
  Fin.cons i u

theorem sum_head (n : ℕ) (φ : LetterWord I (n + 1) → ℝ) :
    ∑ u, φ u = ∑ i, ∑ v, φ (joinLetter i v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => I)).sum_comp φ, Fintype.sum_prod_type]
  rfl

@[simp] theorem word_join (n : ℕ) (i : I) (u : LetterWord I n) :
    b.word (n+1) (joinLetter i u) = b.step i ∘ b.word n u := by
  simp only [word, joinLetter, Fin.cons_zero, Fin.tail_cons]

@[simp] theorem prob_join (n : ℕ) (i : I) (u : LetterWord I n) :
    b.prob (n+1) (joinLetter i u) = b.weight i * b.prob n u := by
  simp only [prob, joinLetter, Fin.cons_zero, Fin.tail_cons]

theorem prob_sum (n : ℕ) : ∑ u, b.prob n u = 1 := by
  induction n with
  | zero => simp [prob]
  | succ n ih =>
    rw [sum_head]
    simp only [prob_join, ← Finset.mul_sum, ih, mul_one, b.total]

/-- A positive lower bound on all letter weights, reduced if needed. -/
theorem weight_floor : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ i, δ ≤ b.weight i := by
  obtain ⟨i, _, _, _⟩ := b.covers _ b.mem
  have hn : (Finset.univ : Finset I).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image _ b.weight hn
  refine ⟨min (b.weight j) (1/2), lt_min (b.pos j) (by norm_num), ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt (by norm_num)
  · intro k
    exact (min_le_left _ _).trans (hj k (Finset.mem_univ _))

end Blocks
end CompactOrbit
