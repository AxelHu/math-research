import SpectralThresholds.Clip

/-! Uniformly smaller errors than the prescribed envelope at every late rank. -/

noncomputable section
namespace SpectralThresholds
open Filter Finset
open scoped Topology

lemma reservoir_mono {q : ℕ → ℝ} (hq : ∀ i, 0 ≤ q i) : Monotone (reservoir q) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [reservoir_succ]
  exact le_add_of_nonneg_right (hq i)

lemma reservoir_grows {q : ℕ → ℝ} (hq : ∀ i, 0 ≤ q i) (h : ¬ Summable q) :
    Tendsto (reservoir q) atTop atTop :=
  tendsto_atTop_add_const_left atTop 1
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg hq).mp h)

variable {ε d s F : ℕ → ℝ}

theorem scaled_envelope (hs : DecreasingFromOne s) (h0 : Tendsto s atTop (𝓝 0))
    (he : DecreasingFromOne ε) (hd : ∀ k, 0 ≤ d (k+1))
    (hf : Monotone F) (hpos : ∀ k, 0 ≤ F k)
    (hcap : ∀ k, F (k+1) * d (k+1) ≤ drop s (k+1))
    (herr : ∀ j : ℕ, ε (2^j) ≤ ∑' i : ℕ, d (i+(j+1)))
    {m j : ℕ} (hl : 2^j ≤ m) (hu : m < 2^(j+1)) :
    F (j+1) * ε m ≤ s m := by
  have htt := tail_drops hs h0 (j+1)
  have ht (i : ℕ) : F (j+1) * d (i+(j+1)) ≤ drop s (i+(j+1)) := by
    have hfi := hf (Nat.le_add_left (j+1) i)
    rw [← Nat.add_assoc] at hfi ⊢
    exact (mul_le_mul_of_nonneg_right hfi (hd _)).trans (hcap _)
  have hn (i : ℕ) : 0 ≤ F (j+1) * d (i+(j+1)) := by
    rw [← Nat.add_assoc]
    exact mul_nonneg (hpos _) (hd _)
  have hsum := htt.summable.of_nonneg_of_le hn ht
  calc
    _ ≤ F (j+1) * ∑' i : ℕ, d (i+(j+1)) :=
      mul_le_mul_of_nonneg_left ((he (by positivity) hl).trans (herr j)) (hpos _)
    _ = ∑' i : ℕ, F (j+1) * d (i+(j+1)) := (tsum_mul_left).symm
    _ ≤ ∑' i : ℕ, drop s (i+(j+1)) := hsum.tsum_le_tsum ht htt.summable
    _ = s (2^(j+1)) := htt.tsum_eq
    _ ≤ s m := hs (lt_of_lt_of_le (by positivity) hl) hu.le

theorem small_envelope (hs : DecreasingFromOne s) (h0 : Tendsto s atTop (𝓝 0))
    (he : DecreasingFromOne ε) (hn : ∀ m, 0 ≤ ε m) (hd : ∀ k, 0 ≤ d (k+1))
    (hf : Monotone F) (hpos : ∀ k, 0 ≤ F k) (hg : Tendsto F atTop atTop)
    (hcap : ∀ k, F (k+1) * d (k+1) ≤ drop s (k+1))
    (herr : ∀ j : ℕ, ε (2^j) ≤ ∑' i : ℕ, d (i+(j+1))) :
    ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ε m ≤ δ * s m := by
  intro δ hδ
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hg.eventually (eventually_ge_atTop (1/δ)))
  filter_upwards [eventually_ge_atTop ((2:ℕ)^J)] with m hm
  obtain ⟨j,hl,hu⟩ := exists_nat_pow_near
    ((one_le_pow₀ (show (1:ℕ) ≤ 2 by decide) (n := J)).trans hm)
    (show (1:ℕ) < 2 by decide)
  have hj : J ≤ j+1 := by
    by_contra! h
    exact hu.not_ge ((pow_le_pow_right₀ (by decide) h.le).trans hm)
  have hx := (mul_le_mul_of_nonneg_right (hJ _ hj) (hn m)).trans
    (scaled_envelope hs h0 he hd hf hpos hcap herr hl hu)
  rw [div_mul_eq_mul_div, one_mul] at hx
  exact (div_le_iff₀' hδ).mp hx

end SpectralThresholds
