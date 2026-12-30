module

public import PriceTrunc.Overlap

/-!
# Local truncation after bending the outgoing wires

* `truncate` constructs an orthogonal left projection with an operator
  norm bound and a discarded dimension bound for any rectangular map.
* `truncate_flat` also bounds the discarded mass for every flat target.
* `bend_entry` and `hsSq_bend_wire_le` implement the index move and its
  energy estimate for a local contraction with incoming and outgoing wires.
* `wire_truncation` combines these estimates at the threshold used in the
  overlap argument. `half_overlap` bounds the loss after successive lifted
  contractions on a common joint register.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Truncation

open Real Finset Module

variable {ι ν κ ο : Type*} [Fintype ι] [Fintype ν] [Fintype κ] [Fintype ο]

/-- The outgoing wire factor cancels the amplitude of its normalized
entangled pair, entry by entry. -/
theorem bend_cancel [Nonempty ο] (F : Register ι →L[ℂ] Register (κ × ο))
    (i : ι) (j : ο) (k : κ) :
    (√(Fintype.card ο : ℝ) : ℂ)⁻¹ *
      (bend F (EuclideanSpace.basisFun (ι × ο) ℂ (i,j))).ofLp k =
        (F (EuclideanSpace.basisFun ι ℂ i)).ofLp (k,j) := by
  have hp : 0 < (Fintype.card ο : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hp).ne'
  rw [bend_entry,inv_mul_cancel_left₀ hn]

/-- At one site, let ι and κ index the initial and final marginal supports,
and ν and ο the combined incoming and outgoing registers. A single
projection works simultaneously for every flat joint target at that site. -/
theorem wire_truncation (F : Register (ι × ν) →L[ℂ] Register (κ × ο)) (hF : ‖F‖ ≤ 1)
    {s t : ℝ} {m : ℕ} (hm : 0 < m)
    (hs : (Fintype.card ο : ℝ) * Fintype.card ν * Fintype.card ι ≤ Fintype.card κ * exp s) :
    let B := bend F
    let R := 2 * (m : ℝ) * exp ((s + 2 * t) / 2)
    ∃ K : Submodule ℂ (Register κ),
      ‖K.starProjection.comp B‖ ≤ R ∧
      (finrank ℂ ((1 - K.starProjection).toLinearMap.range) : ℝ) ≤ hsSq B / R^2 ∧
      ‖(R : ℂ)⁻¹ • (K.starProjection.comp B)‖ ≤ 1 ∧
      ∀ {σ : Type*} [Fintype σ] (V : Register (κ × σ)), Flat V →
        ‖lift σ K.starProjection‖ ≤ 1 ∧
        ‖V - lift σ K.starProjection V‖ ≤ exp (-t) / (2 * m) := by
  let R := 2 * (m : ℝ) * exp ((s + 2 * t) / 2)
  have hr : 0 < R := mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hm)) (exp_pos _)
  have he := (hsSq_bend_wire_le F hF).trans hs
  obtain ⟨K,hb,hd,hc,hv⟩ := truncate_flat (bend F) hr he
  refine ⟨K,hb,hd,hc,?_⟩
  intro σ _ V hV
  refine ⟨lift_contraction σ K.starProjection_norm_le,?_⟩
  rw [lift_complement,← overlap_budget m s t]
  exact hv V hV

end PhasePrices.Truncation
