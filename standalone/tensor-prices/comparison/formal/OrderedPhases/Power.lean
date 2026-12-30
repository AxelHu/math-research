module

public import OrderedPhases.Gluing

@[expose] public section

/-!
# Uniform power theorem conditional on the combinatorial gluing lemma

Use each fixed word simultaneously on the entire input family. Summing
the resulting loss inequalities replaces a worst-class pigeonhole step
by a sum of costs. Coordinatewise repair supplies a detector family
without needing a matrix norm. The exponent is independent of the
number of inputs, their phases and their individual distributions.
-/

noncomputable section

namespace OrderedPhases.Power

variable {X J D K I : Type} [Fintype X] [Fintype J] [Fintype K]
  (L : J → X → D) (W : K → Word X) (T : K → ℕ) (τ : ℝ)

def exponent := τ / max τ (∑ k, cost τ (W k) (T k))

omit [Fintype X] in
theorem exponent_pos (ht : 0 < τ) : 0 < exponent W T τ :=
  div_pos ht (lt_of_lt_of_le ht (le_max_left _ _))

omit [Fintype X] in
theorem exponent_le (ht : 0 < τ) : exponent W T τ ≤ 1 :=
  (div_le_one (lt_of_lt_of_le ht (le_max_left _ _))).mpr (le_max_left _ _)

variable [Fintype I] [DecidableEq I] (μ : I → Law X) (q : I → X → Circle)

theorem upper (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x)
    (hp : ∀ i, 0 < value L (μ i) (q i)) (hg : ∀ k, Glues L (W k) (T k))
    (hd : ∀ i, τ * loss (value L (μ i) (q i)) ≤ ∑ k, defect (q i) (W k)) :
    joint L μ q ≤ (∏ i, value L (μ i) (q i)) ^ exponent W T τ := by
  have hprod := Finset.prod_pos (s := Finset.univ) (fun i _ => hp i)
  have hpow := Real.rpow_pos_of_pos hprod (exponent W T τ)
  by_cases hB : 0 < joint L μ q
  · have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
    have h₂ := Finset.sum_le_sum (s := Finset.univ)
      (fun k _ => one_word L μ q (hg k) ht hm hB)
    rw [← Finset.mul_sum,Finset.sum_comm,← loss_prod hp] at h₁
    rw [← Finset.sum_mul] at h₂
    have h₃ := (h₁.trans h₂).trans (mul_le_mul_of_nonneg_right (le_max_right τ _)
      (loss_nonneg hB (joint_le L μ q)))
    have h₄ : exponent W T τ * loss (∏ i, value L (μ i) (q i)) ≤ loss (joint L μ q) := by
      rw [exponent,div_mul_eq_mul_div,div_le_iff₀' (lt_of_lt_of_le ht (le_max_left _ _))]
      exact h₃
    rw [← Real.log_le_log_iff hB hpow,Real.log_rpow hprod]
    rwa [loss,loss,mul_neg,neg_le_neg_iff] at h₄
  exact (le_of_not_gt hB).trans hpow.le

variable [Nonempty X] [Finite D]

theorem bounds (hs : Separates L) (V : X → Word X) (U : X → ℕ)
    (hv : Repairs L V) (hg : ∀ x, Glues L (V x) (U x))
    (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x) :
    (∏ i, value L (μ i) (q i)) ≤ joint L μ q ∧
      joint L μ q ≤ (∏ i, value L (μ i) (q i)) ^ exponent V U τ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨lower L μ q,upper L V U τ μ q ht hm
    (fun i => ht.trans_le ((hm i x).trans (atom_le L _ _ hs x))) hg
    (fun i => input_loss L _ _ hs hv ht (hm i))⟩

/-- Quantification of the exponent precedes all input data. -/
def Uniform : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (μ : I → Law X) (q : I → X → Circle),
      (∀ i x, τ ≤ (μ i).mass x) →
      (∏ i, value L (μ i) (q i)) ≤ joint L μ q ∧
        joint L μ q ≤ (∏ i, value L (μ i) (q i)) ^ θ

omit [Finite D] in
theorem uniform [Fintype D] [DecidableEq X] [DecidableEq D] (hs : Separates L)
    (hl : Lifts L) (hg : Gluing L) (ht : 0 < τ) : Uniform L τ := by
  obtain ⟨V,hv⟩ := repair_words L hl
  choose U hu using fun x => hg _ (hv.1 x)
  refine ⟨exponent V U τ,exponent_pos V U τ ht,exponent_le V U τ ht,?_⟩
  intro I _ _ μ q hm
  exact bounds L τ μ q hs V U hv hu ht hm

end OrderedPhases.Power
