import CompactOrbit.Escape

/-!
# Exponential bounds on exact atoms

Every layer of m letters excludes one branch. This applies after any
conditioning prefix because invertible affine maps preserve proper slices.
-/

noncomputable section
open scoped Classical

namespace CompactOrbit.Blocks

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : Blocks I E}

def atom (b : Blocks I E) (n : ℕ) (L : E →L[ℝ] ℝ) (t : ℝ) : ℝ :=
  ∑ u, b.prob n u * if L (b.word n u b.point) = t then 1 else 0

def tailAtom (b : Blocks I E) {m : ℕ} (u : LetterWord I m) (n : ℕ)
    (L : E →L[ℝ] ℝ) (t : ℝ) : ℝ :=
  ∑ v, b.prob n v * if L (b.word m u (b.word n v b.point)) = t then 1 else 0

omit [FiniteDimensional ℝ E] in
theorem split_atom (b : Blocks I E) (n m : ℕ) (L : E →L[ℝ] ℝ) (t : ℝ) :
    b.atom (n+m) L t = ∑ u, b.prob m u * b.tailAtom u n L t :=
  b.split_sum m n (fun f => if L (f b.point) = t then 1 else 0)

theorem tail_le {C : ℝ} {n : ℕ}
    (h : ∀ D : E →L[ℝ] ℝ, D ≠ 0 → ∀ s, b.atom n D s ≤ C) {m : ℕ}
    (u : LetterWord I m) (L : E →L[ℝ] ℝ) (hl : L ≠ 0) (t : ℝ) :
    b.tailAtom u n L t ≤ C := by
  obtain ⟨D, hd, s, he⟩ := b.pull_slice m u L hl t
  simpa only [tailAtom, atom, he] using h D hd s

omit [FiniteDimensional ℝ E] in
theorem tail_zero {m : ℕ} {u : LetterWord I m} {L : E →L[ℝ] ℝ} {t : ℝ}
    (h : ∀ x ∈ b.carrier, L (b.word m u x) ≠ t) (n : ℕ) :
    b.tailAtom u n L t = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  rw [if_neg (h _ (b.word_mem _ v b.point b.mem)), mul_zero]

theorem missing_step {n m : ℕ} {δ C : ℝ}
    (hm : Missing b m) (hd : ∀ u, δ ≤ b.prob m u) (hc : 0 ≤ C)
    (h : ∀ D : E →L[ℝ] ℝ, D ≠ 0 → ∀ s, b.atom n D s ≤ C)
    (L : E →L[ℝ] ℝ) (hl : L ≠ 0) (t : ℝ) :
    b.atom (n + m) L t ≤ C * (1 - δ) := by
  obtain ⟨z, hz⟩ := hm L hl t
  rw [split_atom]
  calc
    _ ≤ ∑ u, (b.prob m u * C - if u = z then b.prob m z * C else 0) := by
      apply Finset.sum_le_sum
      intro u _
      by_cases hu : u = z
      · subst u
        simp [tail_zero hz n]
      · rw [if_neg hu, sub_zero]
        exact mul_le_mul_of_nonneg_left (tail_le h u L hl t) (b.prob_pos _ _).le
    _ = C * (1 - b.prob m z) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, b.prob_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    _ ≤ C * (1 - δ) := mul_le_mul_of_nonneg_left (sub_le_sub_left (hd z) _) hc

theorem Missing.decay {m : ℕ} {δ : ℝ}
    (hm : Missing b m) (hd : ∀ u, δ ≤ b.prob m u) (hd' : δ < 1)
    (k : ℕ) (L : E →L[ℝ] ℝ) (hl : L ≠ 0) (t : ℝ) :
    b.atom (k*m) L t ≤ (1 - δ) ^ k := by
  induction k generalizing L t with
  | zero =>
    rw [zero_mul, pow_zero]
    calc
      _ ≤ ∑ u, b.prob 0 u := by
        apply Finset.sum_le_sum
        intro u _
        split_ifs
        · simp
        · rw [mul_zero]
          exact (b.prob_pos _ _).le
      _ = 1 := b.prob_sum 0
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    exact missing_step hm hd (pow_nonneg (sub_nonneg.mpr hd'.le) _) ih L hl t

/-- Evaluation at a single base point is a coarsening of the full reading. -/
theorem pool_le_atom (b : Blocks I E) (Q : Submodule ℝ E) (hq : Q ≠ ⊥) :
    ∃ L : E →L[ℝ] ℝ, L ≠ 0 ∧ ∀ n u, pool (b.prob n) (b.word n) Q u ≤
      b.atom n L (L (b.word n u b.point)) := by
  have hex : ∃ x ∈ Q, x ≠ (0 : E) := by
    by_contra! hn
    exact hq (eq_bot_iff.mpr (fun x hx => hn x hx))
  obtain ⟨x, hx, hne⟩ := hex
  let L : E →L[ℝ] ℝ := (innerSL ℝ x).comp Q.starProjection
  refine ⟨L, ?_, ?_⟩
  · intro he
    have h := DFunLike.congr_fun he x
    change inner ℝ x (Q.starProjection x) = 0 at h
    rw [Submodule.starProjection_eq_self_iff.mpr hx, inner_self_eq_zero] at h
    exact hne h
  · intro n u
    apply Finset.sum_le_sum
    intro v _
    split_ifs with hv ht ht
    · simp
    · exfalso
      apply ht
      exact congrArg (innerSL ℝ x) (congrFun hv b.point)
    · simpa using (b.prob_pos n v).le
    · simp

theorem Missing.pool_decay {m : ℕ} {δ : ℝ}
    (hm : Missing b m) (hd : ∀ u, δ ≤ b.prob m u) (hd' : δ < 1)
    (Q : Submodule ℝ E) (hq : Q ≠ ⊥) (k : ℕ) (u : LetterWord I (k*m)) :
    pool (b.prob (k*m)) (b.word (k*m)) Q u ≤ (1 - δ) ^ k := by
  obtain ⟨L, hl, he⟩ := b.pool_le_atom Q hq
  exact (he _ u).trans (hm.decay hd hd' k L hl _)

end CompactOrbit.Blocks
