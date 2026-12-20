import QuarterGap.Peak

/-! Join the finite-trial limit and the two contact comparisons. -/

noncomputable section

namespace QuarterGap

theorem quarter_from_trials {B F v u s x z y w X C : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hv' : v < 1)
    (hx : 1 < x) (hX : x ≤ X) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hB : B = 1-v*u*s) (hz : u*(z-s) = x-1) (hl : u*(w-s) = y-1)
    (hℓ : y-v*u*w ≤ F) (hf : 0 ≤ F) (hf' : F ≤ 1)
    (hC : 0 ≤ C) (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Nonempty (Trial F (v*u) x z C ε)) :
    let a := 1-1/X
    B-F ≤ envelope a v ∧ envelope a v ≤ peak a ∧ peak a < 1/4 := by
  obtain ⟨ha,ha'⟩ := entropy_parameter (hx.trans_le hX)
  have hh := high_rate hx hf hf' hC h
  exact ⟨contact_bound hu hv hv' hx hX hy hw hB hz hl hh hℓ,
    envelope_peak ha hv hv',strict_quarter ha ha'⟩

/-- A high rate larger than one cannot minimize a strictly positive
saturation cost. This implication uses only arbitrarily small orders. -/
theorem cheapest {x z η : ℝ} (hx : 1 < x) (hz : 0 < z)
    (h : ∀ ε : ℝ, 0 < ε → η ≤ z/x + ε) : η < z := by
  have hl : z/x < z := div_lt_self hz hx
  have he : 0 < (z - z/x)/2 := by linarith
  linarith [h _ he]

end QuarterGap
