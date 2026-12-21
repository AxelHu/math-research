import IrregularPins.Rows

/-! The finite single-band estimate for all classes combined. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {X Θ F I U B O : Type*} [Fintype X] [Fintype Θ] [Fintype F] [Fintype I]
  [Fintype U] [Fintype B] [Fintype O]
  {ρ : Law X} {κ : Law Θ} {Y : ℕ → X × Θ → U} {V : ℕ → Θ → B}
  {D Z J : ℕ} {d s t N q ζ β e F₀ A K H L C C₀ E b ε : ℝ}

/-- No tilted entropy inequality is an assumption. The zoom bound is
per coarse cell. The geometric and counting hypotheses on the rows are
only needed at positive initial energy with affordable logarithmic cost. -/
theorem single_band
    (T : Tilt (X × Θ) O J) (hμ : T.μ = ρ.pair κ)
    (hb : 0 < b) (he : 0 < ε) (ht : ∀ x, T.A J x ≤ b)
    (hd : 1 ≤ d) (hz : 0 ≤ ζ) (ha : 0 ≤ A) (hc : 0 ≤ C) (hL : 0 ≤ L) (hc₀ : 0 ≤ C₀)
    (S : Stops N (bits D) (bits Z) q (weight (d-1)) (zoomFraction d ζ) β F₀)
    (W : Readings ρ κ T.E Y V D Z N d q ζ β e (exp K) A H C)
    (hk : Known (T.cell 0) (pin (bucket κ V q ζ N D)))
    (R : ∀ j : Option (Fin (D+1)),
      let T₀ := part T (pin (bucket κ V q ζ N D)) hk j
      ∀ h₀ : 0 < T₀.delta, log (b/T₀.delta) ≤ K →
        Nonempty (Rows F I ρ κ (T₀.law h₀) T₀.E (Y D) (Y Z) (V D)
          (d-1) s t N (exp K) A H L C₀ E))
    (hgap : allowance (d-1) s t q (weight (d-1)) N (rowError E A K H L C₀) F₀ A K H C <
      gain q (weight (d-1)) ζ β (zoomFraction d ζ) * N) :
    T.delta ≤ (↑(D+2:ℕ):ℝ) * (b * exp (-K)) := by
  rw [← class_card D]
  refine part_bound T (pin (bucket κ V q ζ N D)) hk ?_
  intro j
  let T₀ := part T (pin (bucket κ V q ζ N D)) hk j
  by_cases hh : 0 < T₀.delta
  · have hp := class_active T hμ (bucket κ V q ζ N D) hk j hh
    have hw := select_reading W (zero_lt_one.trans_le hd) S.dim hz j hp
    have hw' : Alternative ρ κ T₀.E (Y D) (Y Z) (V D)
        N (bits D) (bits Z) q (zoomFraction d ζ) β A (exp K) H C ζ := hw
    have ht₀ : T₀.μ = ρ.pair κ := hμ
    refine (tilt_bound T₀ ht₀ S ha hc hb he ht hw' ?_ hgap).le
    intro h₀ hcst
    obtain ⟨r⟩ := R j h₀ hcst
    have hr : b/T₀.delta ≤ exp K := by
      rw [← log_le_log_iff (div_pos hb h₀) (exp_pos _),log_exp]
      exact hcst
    have tr := of_tilt T₀ h₀ hb ht he hcst hr
    rw [ht₀] at tr
    exact r.estimates tr (sub_nonneg.mpr hd) ha hL hc₀
  · exact (le_of_not_gt hh).trans (mul_pos hb (exp_pos _)).le

end IrregularPins
