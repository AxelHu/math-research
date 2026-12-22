import CutOverlaps.GroupGainAverage

/-! The selector need not be fair. Every independent summand has a
nonnegative gain, so one may retain the common part of the two
selector probabilities in a lower bound for the expected gain. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.GroupGain

def reserve (τ : Measure Bool) := 2 * min (τ.real {false}) (τ.real {true})

variable (τ : Measure Bool) [IsProbabilityMeasure τ]

omit [IsProbabilityMeasure τ] in
theorem reserve_pos (pos : ∀ i, 0 < τ.real {i}) : 0 < reserve τ :=
  mul_pos (by norm_num) (lt_min (pos false) (pos true))

theorem selector (f : Bool → ℝ) (hf : ∀ i, 0 ≤ f i) :
    reserve τ * (∫ i, f i ∂coin) ≤ ∫ i, f i ∂τ := by
  rw [coin_mean,integral_fintype Integrable.of_finite]
  simp only [reserve,smul_eq_mul,Fintype.sum_bool]
  linarith only [mul_le_mul_of_nonneg_right (min_le_left (τ.real {false}) (τ.real {true}))
    (hf false),mul_le_mul_of_nonneg_right (min_le_right (τ.real {false}) (τ.real {true}))
    (hf true)]

theorem reserve_le : reserve τ ≤ 1 := by
  simpa only [integral_const,probReal_univ,one_smul,mul_one] using selector τ (fun _ => 1) (fun _ => zero_le_one)

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
  (P : Measure A) [IsProbabilityMeasure P]

theorem average_selector (f : A × Bool → ℝ) {u : ℝ} (hu : ∀ x, u ≤ f x) :
    reserve τ * ((∫ s, f s ∂(P.prod coin))-u) ≤ (∫ s, f s ∂(P.prod τ))-u := by
  have h (a : A) : reserve τ * (∫ i, f (a,i)-u ∂coin) ≤
      ∫ i, f (a,i)-u ∂τ := selector τ _ (fun i => sub_nonneg.mpr (hu (a,i)))
  have e := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite h
  rw [integral_const_mul] at e
  rw [integral_prod f Integrable.of_finite,integral_prod f Integrable.of_finite]
  simpa only [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const,probReal_univ,one_smul] using e

theorem reserve_coin : reserve coin = 1 := by
  rw [reserve,coin_mass,coin_mass,min_self]
  norm_num

private theorem scale_gain {a b c d t : ℝ} (pa : 0 < a) (la : a ≤ 1)
    (h : c*t ≤ 2*b+1) (h' : a*b ≤ d) : a*c*t ≤ 2*d+1 := by
  linarith only [la,mul_le_mul_of_nonneg_left h pa.le,h']

universe u
variable {X B : Type u}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
  (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure B) [IsProbabilityMeasure Q]
  {L : ℕ} {δ c : ℝ}

theorem biased_step (pos : ∀ i, 0 < τ.real {i}) (Z : A → Bool → B → ℝ)
    (inc : ∀ a, Increment Q L δ c (fun b => Z a false b - Z a true b))
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (x : X → ℤ) :
    (reserve τ * c) * ((1-δ)*L - cost (μ.prod μ) (gap x x)) ≤
      2 * ((∫ s, joined μ Q x (entry L Z s) ∂(P.prod τ)) - cost μ x) + 1 :=
  scale_gain (reserve_pos τ pos) (reserve_le τ)
    (average_step μ P Q (L := L) (δ := δ) (c := c) Z inc hd hc x)
    (average_selector τ P (fun s => joined μ Q x (entry L Z s))
      (fun _ => joined_ge μ Q x _))

end CutOverlaps.GroupGain
