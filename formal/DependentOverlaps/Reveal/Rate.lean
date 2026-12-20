import DependentOverlaps.Reveal.Dyadic

/-!
From the averaged one-coordinate inequality to a uniform exponential rate.
The entropy and the divergence in this file are expressed in nats.
-/

noncomputable section

namespace DependentOverlaps.Reveal

variable {n L : ℕ} {a B : ℝ} {u f k : ℕ → ℝ}

theorem CutBounds.initial (h : CutBounds n a B u k) (hL : 2*B + a ≤ (L : ℝ)*a) :
    a * n / (2 : ℝ)^(L+1) ≤ k 0 := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simpa using h.kl 0 le_rfl
  let m := n / 2^L
  have hmn : m * 2^L ≤ n := Nat.div_mul_le_self _ _
  have hp : 0 < (2 : ℕ)^L := by positivity
  have hmle : m ≤ m * 2^L := Nat.le_mul_of_pos_right m hp
  have hb : a + k 1 ≤ k 0 := by
    have hs := h.step 0 hn
    simp only [Nat.cast_zero, zero_mul, zero_add] at hs
    linarith
  have hk : a * ((m : ℝ)+1) / 2 ≤ k 0 := by
    obtain hm | hm := Nat.eq_zero_or_pos m
    · rw [hm, Nat.cast_zero]
      linarith only [hb, h.kl 1 hn, h.positive]
    have h₁ := h.dyadic m hm L hmn
    have h₂ := h.antitone hm (hmle.trans hmn)
    have h₃ := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    have h₄ := mul_le_mul_of_nonneg_left (h.entropy (m*2^L) hmn).2
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    have h₅ := mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      (h.entropy m (hmle.trans hmn)).1
    linarith only [h₁, h₂, h₃, h₄, h₅, h.kl _ hmn, hb, h.positive]
  refine le_trans ?_ hk
  have hq : n < m * 2^L + 2^L := Nat.lt_div_mul_add hp
  have hq' : (n : ℝ) < m * (2 : ℝ)^L + 2^L := by exact_mod_cast hq
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^(L+1))).mpr
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hq'.le h.positive.le]

/-- `f j` is the average conditional entropy of the j hidden coordinates.
`k j` is the divergence between the laws of the revealed coordinates. -/
structure AveragedBounds (n : ℕ) (a B : ℝ) (f k : ℕ → ℝ) : Prop where
  positive : 0 < a
  entropy : ∀ i ≤ n, 0 ≤ f i ∧ f i ≤ (i : ℝ) * B
  alphabet : 0 ≤ B
  kl : ∀ i ≤ n, 0 ≤ k i
  decrease : ∀ i < n, k (i+1) ≤ k i
  step : ∀ i < n, a * ((i : ℝ)+1) ≤
    ((i : ℝ)+1) * (f (i+1) - f i) - f (i+1) + ((i : ℝ)+1) * (k i - k (i+1))

theorem AveragedBounds.normalize (h : AveragedBounds n a B f k) :
    CutBounds n a B (fun i => f i / i) k := by
  refine ⟨h.positive, ?_, h.kl, h.decrease, ?_⟩
  · intro i hi
    refine ⟨div_nonneg (h.entropy i hi).1 (Nat.cast_nonneg _), ?_⟩
    by_cases hz : i = 0
    · simpa [hz] using h.alphabet
    apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz) : (0 : ℝ) < i)).mpr
    simpa only [mul_comm] using (h.entropy i hi).2
  intro i hi
  have hv (j : ℕ) (hj : j ≤ n) : (j : ℝ) * (f j / j) = f j := by
    by_cases hz : j = 0
    · have hh := h.entropy j hj
      rw [hz, Nat.cast_zero, zero_mul] at hh ⊢
      exact le_antisymm hh.1 hh.2
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hz)
  have hs := h.step i hi
  have he := hv (i+1) hi
  have he' := hv i (by omega)
  rw [Nat.cast_succ] at he ⊢
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (i : ℝ)+1 by positivity)
  rw [← he, ← he'] at hs
  linarith only [hs]

theorem AveragedBounds.exponential (h : AveragedBounds n a B f k)
    (hL : 2*B + a ≤ (L : ℝ)*a) {p : ℝ} (hp : 0 < p) (hcost : k 0 = -Real.log p) :
    p ≤ Real.exp (-(a * n / (2 : ℝ)^(L+1))) := by
  have h₀ := h.normalize.initial hL
  rw [hcost] at h₀
  calc
    p = Real.exp (Real.log p) := (Real.exp_log hp).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end DependentOverlaps.Reveal
