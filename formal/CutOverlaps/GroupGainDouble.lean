import CutOverlaps.GroupGainWeights

/-! The signed deficit contracts under doubling. The number of
groups, the label alphabet and the law of the hidden sample play no
role in the contraction factor. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.GroupGain

private theorem combine {c w h p x y u : ℝ} (hc : 0 ≤ c)
    (a : p + h ≤ 2*x) (b : c*(w-p) ≤ 2*(y-u)+1) :
    c*(w+h) ≤ (2*c)*x + 2*(y-u) + 1 := by
  linarith only [mul_le_mul_of_nonneg_left a hc,b]

private theorem collected {c w h x y : ℝ}
    (a : c*(w+h) ≤ (2*c)*x + 2*(y-h) + 1) (b : y ≤ x) :
    c*(w-h) ≤ 2*(1+c)*(x-h)+1 := by
  linarith only [a,b]

variable {A B : Type*}
  [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
  (P : Measure A) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]
  {L : ℕ} {δ c : ℝ}

theorem biased_doubling (τ : Measure Bool) [IsProbabilityMeasure τ]
    (pos : ∀ i, 0 < τ.real {i}) (Z : A → Bool → B → ℝ)
    (inc : ∀ a, Increment Q L δ c (fun b => Z a false b - Z a true b))
    (hd : 0 ≤ δ) (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    let h := rate (P.prod τ) Q (entry L Z)
    (reserve τ * c) * ((1-δ)*L - h n) ≤ 2*(1+reserve τ*c)*(h (n+n) - h n) + 1 := by
  let d := reserve τ * c
  have pd : 0 ≤ d := mul_nonneg (reserve_pos τ pos).le hc
  let r := entry L Z
  let σ := copies (P.prod τ) n
  let μ := copies Q n
  let h := rate (P.prod τ) Q r
  let v := fun s : Fin n → A × Bool => total r s
  let e := fun s => ∫ t, joined μ μ (v s) (v t) ∂σ
  let g := fun s => ∫ t, joined μ Q (v s) (r t) ∂(P.prod τ)
  let a := fun s => cost μ (v s)
  have bound (s) : d * ((1-δ)*L + h n) ≤ (2*d)*e s + 2*(g s-a s) + 1 :=
    combine pd (average_triangle μ σ μ (v s) v)
      (biased_step τ P μ Q (L := L) (δ := δ) (c := c) pos Z inc hd hc (v s))
  have sum := integral_mono (μ := σ) Integrable.of_finite Integrable.of_finite bound
  have E : (∫ s, e s ∂σ) = h (n+n) := (rate_add (P.prod τ) Q r n n).symm
  have G : (∫ s, g s ∂σ) = h (n+1) := (rate_succ (P.prod τ) Q r n).symm
  have A : (∫ s, a s ∂σ) = h n := rfl
  simp only [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_const_mul,E,G,A] at sum
  exact collected sum (rate_mono (P.prod τ) Q r (show n+1 ≤ n+n by omega))

theorem doubling (Z : A → Bool → B → ℝ)
    (inc : ∀ a, Increment Q L δ c (fun b => Z a false b - Z a true b))
    (hd : 0 ≤ δ) (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    let h := rate (P.prod coin) Q (entry L Z)
    c * ((1-δ)*L - h n) ≤ 2*(1+c)*(h (n+n) - h n) + 1 := by
  have pos (i : Bool) : 0 < coin.real {i} := by rw [coin_mass]; norm_num
  simpa only [reserve_coin,one_mul] using
    biased_doubling P Q (L := L) (δ := δ) (c := c) coin pos Z inc hd hc hn

end CutOverlaps.GroupGain
