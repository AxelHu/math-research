import AnalyticOverlaps.GuardChain
import AnalyticOverlaps.SlotLetters

/-! From witnessed finite graphs for each prescribed pair to the
entropy of the entire row of independent letters. This eliminates the
first-return probability input of the decoding theorem. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset Real
open scoped Classical

variable {Λ A C Y Z : Type*} {n K L k : ℕ}
variable [Fintype Λ] [Nonempty Λ] {p : Λ → ℝ}

lemma prob_eq_probability {X : Type*} [Fintype X] (q : X → ℝ) (E : X → Prop) :
    prob q E = Guard.probability q E := by
  simp only [prob, Guard.probability, sum_filter, hit, mul_ite, mul_one, mul_zero]

/-- A history model for one pair of targets and the given guards.
The active steps can depend on the two lists. Their total number
corresponds to at least half of the guard letters, in blocks of length ℓ. -/
structure GuardModel (p : Λ → ℝ) (m : ℕ) (E : Row Λ m → Prop)
    (ℓ : ℕ) (δ : ℝ) where
  steps : ℕ
  cuts : ℕ → Guard.Cut (Row Λ m)
  marked : Finset ℕ
  start : ∃ x, ∀ i, (cuts 0).past i = x
  finish : ∃ x, ∀ i, E i → (cuts steps).label i = x
  times : marked ⊆ range steps
  many : m ≤ 2 * ℓ * marked.card
  layer : ∀ j < steps,
    Guard.Layer (wordLaw p m) E (cuts j) (cuts (j+1)) (j ∈ marked) δ

variable {ℓ : ℕ} {γ δ : ℝ}

lemma GuardModel.bound {E : Row Λ ((L-1)*(K*n)) → Prop}
    (T : GuardModel p ((L-1)*(K*n)) E ℓ δ)
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    (hγ : 0 ≤ γ) (hr : 4 * γ * ℓ * log 2 ≤ δ) :
    prob (wordLaw p ((L-1)*(K*n))) E ≤ returnCost (γ*K) n L := by
  rw [prob_eq_probability]
  apply (Guard.guard_return T.cuts (fun i => (wordLaw_pos hp _ i).le)
    (wordLaw_total hp1 _) T.start T.finish T.times T.layer).trans
  rw [returnCost, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), exp_le_exp]
  have hm : ((L-1:ℕ) : ℝ)*(K*n) ≤ 2 * (ℓ:ℝ) * T.marked.card := by
    exact_mod_cast T.many
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_right hm (mul_nonneg hγ hlog)
  have h₂ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg T.marked.card)
  linarith only [h₁,h₂]

variable [Fintype A] {quotientMap : Row Λ n → A}
variable {b : A → Y} {c : A → C} {z : ProductPacket Λ A n K k → Z}
    {T : LocalTest A (Row Λ (K*n))}

/-- No probability bound on a return or posterior is assumed.
The analytic inputs are encoded by the endpoint conditions and a
history model whose witnessed comparison graphs exclude a short core. -/
theorem entropy_of_guard_graphs (hquotientMap : Function.Surjective quotientMap)
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (hn : 1 ≤ n)
    (hγ : 0 ≤ γ) (hr : 4 * γ * ℓ * log 2 ≤ δ)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4 ≤ γ * K)
    (he : LocalEndpoints T b c z)
    (hf : ∀ (L : ℕ), 2 ≤ L → L ≤ k → ∀ u v : Row (Row Λ n) L,
      (∀ j, c (quotientMap (v j)) = c (quotientMap (u j))) →
      Nonempty (GuardModel p ((L-1)*(K*n))
        (LocalFirst T L (quotientMap ∘ u) (quotientMap ∘ v) ∘ blocks Λ (L-1) (K*n)) ℓ δ)) :
    (1 - relativeLoss (Fintype.card Λ) n) * k * entropy (wordLaw p n) (b ∘ quotientMap) (c ∘ quotientMap) ≤
      entropy (wordLaw p (lengthRow n K k))
        (z ∘ products quotientMap ∘ readRow Λ n K k) (report c ∘ products quotientMap ∘ readRow Λ n K k) := by
  apply letters_entropy hquotientMap hp hp1 hn hrate he
  intro L hL hfit u v hc
  obtain ⟨M⟩ := hf L hL hfit u v hc
  exact M.bound hp hp1 hγ hr

end AnalyticOverlaps.Slot
