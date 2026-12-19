import PeakCoeff.TwistedWords

/-! An exponentially strict comparison of the two Fourier partition
sums for a ternary sequence of harmonics. -/

noncomputable section
namespace PeakCoeff
open Filter Topology Finset

def positivePair (c : ℤ → ℝ) (j : ℤ) : ℝ := ∑' b : ℤ, c (j-3*b) * c b

def shiftedPair (c : ℤ → ℝ) (ω : ℝ) (j : ℤ) : ℂ :=
  ∑' b, twoStepTerm c ω j b

def balanced (n : ℕ) : Set (Fin n → ℤ) :=
  {x | ∑ i : Fin n, (9:ℤ)^(i:ℕ) * x i = 0}

def spectrumSum (c : ℤ → ℝ) (n : ℕ) : ℝ :=
  ∑' x : balanced n, ∏ j, positivePair c (x.val j)

def twistedSpectrumSum (c : ℤ → ℝ) (ω : ℝ) (n : ℕ) : ℂ :=
  ∑' x : balanced n, ∏ j, shiftedPair c ω (x.val j)

def pairEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun x := (x.1-3*x.2, x.2)
  invFun x := (x.1+3*x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem pair_summable (c : ℤ → ℝ) (hp : ∀ i, 0 < c i) (hs : Summable c) :
    Summable (positivePair c) ∧ (∀ j, Summable (fun b : ℤ => c (j-3*b)*c b)) := by
  have h0 : 0 ≤ c := fun i => (hp i).le
  have hS : Summable (fun x : ℤ × ℤ => c (x.1-3*x.2)*c x.2) :=
    pairEquiv.summable_iff.mpr (hs.mul_of_nonneg hs h0 h0)
  obtain ⟨h₁,h₂⟩ := (summable_prod_of_nonneg
    (f:=fun x : ℤ × ℤ => c (x.1-3*x.2)*c x.2)
    (fun x => mul_nonneg (h0 _) (h0 _))).mp hS
  exact ⟨h₂,h₁⟩

theorem spectrum_anchor (c : ℤ → ℝ) (hp : ∀ i, 0 < c i) (hs : Summable c)
    (hz : 1 ≤ c 0) (n : ℕ) : 1 ≤ spectrumSum c n := by
  obtain ⟨h₁,h₂⟩ := pair_summable c hp hs
  have hpos (j : ℤ) : 0 ≤ positivePair c j := by
    exact tsum_nonneg (fun i => mul_nonneg (hp _).le (hp _).le)
  have ha : 1 ≤ positivePair c 0 := by
    have h := (h₂ 0).le_tsum 0 (fun b _ => mul_nonneg (hp _).le (hp _).le)
    simp only [mul_zero,sub_zero] at h
    exact le_trans (one_le_mul_of_one_le_of_one_le hz hz) h
  let z : balanced n := ⟨fun _ => 0, by simp [balanced]⟩
  have hsm := (word_total _ hpos h₁ n).summable.subtype (balanced n)
  refine le_trans ?_ (hsm.le_tsum z (fun x _ => prod_nonneg (fun _ _ => hpos _)))
  exact Finset.one_le_prod (fun _ _ => ha)

theorem ternary_spectrum_strict (c : ℤ → ℝ) (hp : ∀ i, 0 < c i) (hs : Summable c)
    (hz : 1 ≤ c 0) {ω : ℝ} (hw : ∀ b : ℤ, ω ≠ b * Real.pi) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ,
      ‖twistedSpectrumSum c ω n‖ ≤ 2*ρ^n*spectrumSum c n := by
  obtain ⟨ρ,hρ,hρ',H⟩ := restricted_word_bound (positivePair c) (shiftedPair c ω)
    (pair_summable c hp hs).1 (two_step_strict c hp hs hw)
  exact ⟨ρ,hρ,hρ',fun n => H n (balanced n) (spectrum_anchor c hp hs hz n)⟩

end PeakCoeff
