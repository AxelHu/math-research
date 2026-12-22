import CutOverlaps.PlaneGainAverage

/-! Scale the planar deficit by one half to reuse the scalar iteration.
At each doubling choose the projection afresh. It is exact at n, and
is used only for a lower bound on the entropy at 2n. -/

noncomputable section
open MeasureTheory Set Filter
namespace CutOverlaps.PlaneGain
open GroupGain Dictionary Cells

private theorem combine {c w h p x y u : ℝ} (hc : 0 ≤ c)
    (a : p + h ≤ 2*x) (b : c*(w-p) ≤ 2*(y-u)+2) :
    c*(w+h) ≤ (2*c)*x + 2*(y-u) + 2 := by
  linarith only [mul_le_mul_of_nonneg_left a hc,b]

private theorem collected {c w h x y : ℝ}
    (a : c*(w+h) ≤ (2*c)*x + 2*(y-h) + 2) (b : y ≤ x) :
    c*(w-h) ≤ 2*(1+c)*(x-h)+2 := by
  linarith only [a,b]

variable {A B : Type*}
  [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
  (P : Measure A) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]
  {L : ℕ} {δ c : ℝ}


theorem plane_double (τ : Measure Bool) [IsProbabilityMeasure τ]
    (pos : ∀ i, 0 < τ.real {i}) (Z : A → Bool → B → ℂ)
    (inc : ∀ a, PlaneIncrement Q L δ c (pairDelta Z a))
    (hd : 0 ≤ δ) (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    let t := slope (P.prod τ) Q (vectorEntry L Z)
    let d := reserve τ * (c/2)
    d * ((1-δ/2)*L - t n/2) ≤ 2*(1+d)*(t (n+n)/2 - t n/2) + 1 := by
  obtain ⟨code,keep,good⟩ := fitting L n Z
  let d := reserve τ * (c/2)
  have pd : 0 ≤ d := mul_nonneg (reserve_pos τ pos).le (by positivity)
  let r := column (vectorEntry L Z) code
  let σ := copies (P.prod τ) n
  let μ := copies Q n
  let h := GroupGain.rate (P.prod τ) Q r
  let v := fun s : Fin n → A × Bool => GroupGain.total r s
  let e := fun s => ∫ t, GroupGain.joined μ μ (v s) (v t) ∂σ
  let g := fun s => ∫ t, GroupGain.joined μ Q (v s) (r t) ∂(P.prod τ)
  let a := fun s => GroupGain.cost μ (v s)
  have bound (s) : d * ((2-δ)*L + h n) ≤ (2*d)*e s + 2*(g s-a s) + 2 := by
    refine combine pd (average_triangle μ σ μ (v s) v) ?_
    dsimp only [g,a,v,r]
    rw [project]
    exact biased μ P Q (L := L) (δ := δ) (c := c) τ pos Z inc hd hc code
      (tower (vectorEntry L Z) s) (good s)
  have sum := integral_mono (μ := σ) Integrable.of_finite Integrable.of_finite bound
  have E : (∫ s, e s ∂σ) = h (n+n) := (rate_add (P.prod τ) Q r n n).symm
  have G : (∫ s, g s ∂σ) = h (n+1) := (rate_succ (P.prod τ) Q r n).symm
  have A : (∫ s, a s ∂σ) = h n := rfl
  simp only [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_const_mul,E,G,A] at sum
  have step := collected sum (rate_mono (P.prod τ) Q r (show n+1 ≤ n+n by omega))
  let t := slope (P.prod τ) Q (vectorEntry L Z)
  have eq : h n = t n := projected code (P.prod τ) Q _ keep
  have le : h (n+n) ≤ t (n+n) := lower code (P.prod τ) Q _ _
  rw [eq] at step
  change d * ((1-δ/2)*L - t n/2) ≤ 2*(1+d)*(t (n+n)/2 - t n/2) + 1
  linarith only [step,mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 1+d)]

end CutOverlaps.PlaneGain
