import CompactOrbit.Blocks

/-!
# Prefix conditioning for the Bernoulli system
-/

noncomputable section
namespace CompactOrbit.Blocks

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : Blocks I E)

/-- A first-block decomposition for every real observable. No injectivity of
the word-to-map map is required. -/
theorem split_sum (m n : ℕ) (φ : (E → E) → ℝ) :
    ∑ u, b.prob (n+m) u * φ (b.word (n+m) u) =
    ∑ u, b.prob m u * ∑ v, b.prob n v * φ (b.word m u ∘ b.word n v) := by
  induction m generalizing φ with
  | zero => simp [prob, word]
  | succ m ih =>
    rw [← Nat.add_assoc, sum_head, sum_head m]
    apply Finset.sum_congr rfl
    intro i _
    simp only [word_join, prob_join, mul_assoc, ← Finset.mul_sum]
    rw [ih (fun f => φ (b.step i ∘ f))]
    rfl

theorem word_covers (m : ℕ) (x : E) (hx : x ∈ b.carrier) :
    ∃ u y, y ∈ b.carrier ∧ b.word m u y = x := by
  induction m generalizing x with
  | zero => exact ⟨Fin.elim0, x, hx, rfl⟩
  | succ m ih =>
    obtain ⟨i, y, hy, rfl⟩ := b.covers x hx
    obtain ⟨u, z, hz, he⟩ := ih y hy
    exact ⟨joinLetter i u, z, hz, by rw [word_join, Function.comp_apply, he]; rfl⟩

theorem prob_floor (m : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ u, δ ≤ b.prob m u := by
  obtain ⟨u, _, _, _⟩ := b.word_covers m _ b.mem
  have hn : (Finset.univ : Finset (LetterWord I m)).Nonempty := ⟨u, Finset.mem_univ _⟩
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image _ (b.prob m) hn
  refine ⟨min (b.prob m v) (1/2), lt_min (b.prob_pos m v) (by norm_num), ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt (by norm_num)
  · exact fun _ => (min_le_left _ _).trans (hv _ (Finset.mem_univ _))

/-- A prefix pulls each nonconstant affine observation back to a nonconstant
affine observation. The inverse is used only for nonvanishing. -/
theorem pull_slice [FiniteDimensional ℝ E] (m : ℕ) (u : LetterWord I m)
    (L : E →L[ℝ] ℝ) (hne : L ≠ 0) (t : ℝ) :
    ∃ D : E →L[ℝ] ℝ, D ≠ 0 ∧ ∃ s : ℝ, ∀ x : E, L (b.word m u x) = t ↔ D x = s := by
  induction m generalizing L t with
  | zero => exact ⟨L, hne, t, fun _ => Iff.rfl⟩
  | succ m ih =>
    let i := u 0
    let T := L.comp ((b.linear i).toContinuousLinearEquiv.toContinuousLinearMap)
    have ht : T ≠ 0 := by
      intro he
      apply hne
      ext x
      have h := DFunLike.congr_fun he ((b.linear i).symm x)
      change L (b.linear i ((b.linear i).symm x)) = 0 at h
      rwa [LinearEquiv.apply_symm_apply] at h
    obtain ⟨D, hd, s, he⟩ := ih (Fin.tail u) T ht (t - L (b.shift i))
    refine ⟨D, hd, s, fun x => ?_⟩
    rw [← he]
    change L (b.linear i (b.word m (Fin.tail u) x) + b.shift i) = t ↔
      L (b.linear i (b.word m (Fin.tail u) x)) = t - L (b.shift i)
    rw [map_add, eq_sub_iff_add_eq]

end CompactOrbit.Blocks
