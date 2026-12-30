module

public import OrderedGluing.Full
public import OrderedGluing.Catalan

@[expose] public section

/-!
# A priori constants

The gluing count can be selected without executing the tree. The
analytic bounds remain valid when the budget is increased. For a
given word length we may use the corresponding Catalan number.
-/

noncomputable section

namespace OrderedPhases.Power

open Stack

variable {X J D I : Type} [Fintype X] [Fintype J]
  {L : J → X → D} {w : Word X} {m n : ℕ}

theorem Glues.mono (h : Glues L w m) (hmn : m ≤ n) : Glues L w n := by
  intro I _ _ μ q τ ht hm
  obtain ⟨Y, hY, ν, Z, v, hl, he, ha, hb⟩ := h I μ q τ ht hm
  have hpow : (2:ℕ)^m ≤ 2^n := pow_le_pow_right₀ (by decide) hmn
  refine ⟨Y, hY, ν, Z, v, hl, he, ?_, ?_⟩
  · intro i y
    have ht' : τ ≤ 1 := by
      by_contra! hn
      have hh := one_lt_pow₀ hn (show (2:ℕ)^m ≠ 0 by positivity)
      exact hh.not_ge ((ha i y).trans (mass_le _ _))
    exact (pow_le_pow_of_le_one ht.le ht' hpow).trans (ha i y)
  exact (pow_le_pow_of_le_one (value_nonneg _ _ _) (joint_le L μ q) hpow).trans hb

theorem budgeted (h : Cancels L w) : Glues L w (budget w.length) := by
  obtain ⟨m, hm, ht⟩ := tree L w h
  rw [ballot_budget] at hm
  exact ht.glues.mono hm

theorem eight_rows (h : Cancels L w) (hl : w.length = 4) : Glues L w 14 := by
  simpa only [hl, budget_four] using budgeted h

variable [Fintype I] [DecidableEq I] (μ : I → Law X) (q : I → X → Circle)

theorem word_estimate (h : Cancels L w) {τ : ℝ} (ht : 0 < τ)
    (hm : ∀ i x, τ ≤ (μ i).mass x) (hb : 0 < joint L μ q) :
    ∑ i, defect (q i) w ≤ cost τ w (budget w.length) * loss (joint L μ q) :=
  one_word L μ q (budgeted h) ht hm hb

theorem budget_bounds [Nonempty X] [Finite D] (hs : Separates L)
    {V : X → Word X} (hv : Repairs L V) {τ : ℝ} (ht : 0 < τ)
    (hm : ∀ i x, τ ≤ (μ i).mass x) :
    (∏ i, value L (μ i) (q i)) ≤ joint L μ q ∧
      joint L μ q ≤ (∏ i, value L (μ i) (q i)) ^
        exponent V (fun x => budget (V x).length) τ :=
  bounds L τ μ q hs V _ hv (fun x => budgeted (hv.1 x)) ht hm

end OrderedPhases.Power
