import AnalyticOverlaps.FieldAvoid

/-!
# The binary choice and a uniform translation estimate

The same choice of the length multiplier works for all comparison
pairs with the stated zero budget.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {Ω J : Set ℂ} {B : Bool → ℂ → ℂ} {σ d R D ρ r q θ a : ℝ} {m : ℕ}
variable {P Q W : ℂ → ℂ}

/-- Select a genuine binary word, then precompose it with m copies of
the same linear contraction. -/
theorem Controlled.select (h : Controlled P Q W Ω J d q m)
    (hB : Blocks B Ω σ ρ D) (hS : Separated B J σ d)
    (hR : 0 < R) (hr : 0 < r) (hroom : ∀ x ∈ J, closedBall x r ⊆ Ω)
    (ha : 0 < |a|) (ht : Ready σ d R r D |a| q θ m) :
    ∃ (w : Fin m → Bool) (U V : ℂ → ℂ),
      ConstantStep P Q W (zoomWord B a m w) U V R θ m := by
  have h₀ := hroom _ hS.origin (mem_closedBall_self hr.le)
  have hs := hS.positive
  have hd := hS.distinct
  let ε := d * σ ^ m / 4
  have he : 0 < ε := by unfold ε; positivity
  have hed : ε ≤ d := by
    unfold ε
    linarith [mul_le_of_le_one_right hd.le (pow_le_one₀ hs.le hS.small (n := m))]
  obtain ⟨Z, hZ, hz⟩ := h.zeros
  obtain ⟨w, hw⟩ := hS.avoid Z hZ
  let G := zoomWord B a m w
  have hg : Zoom G R θ (deriv G 0) := hB.zoom h₀ hR ha (hroom _ hS.origin) ht w
  have hG : G 0 ∈ J := by
    rw [show G 0 = _ from zoomWord_zero w]
    exact hS.maps_binary w hS.origin
  have hb : (σ * |a|) ^ m ≤ ‖deriv G 0‖ ∧ ‖deriv G 0‖ ≤ |a| ^ m :=
    hB.zoom_bounds h₀ w
  have hh := mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ 4 * R by positivity)
  let δ := 4 * R * ‖deriv G 0‖
  have hp : 0 ≤ δ := by unfold δ; positivity
  have hsub : closedBall (G 0) δ ⊆ Ω :=
    (closedBall_subset_closedBall (hh.trans ht.room)).trans (hroom _ hG)
  have hball : closedBall (G 0) δ ⊆ closedBall (binary B m w 0) ε := by
    rw [show G 0 = _ from zoomWord_zero w]
    exact closedBall_subset_closedBall (hh.trans ht.separation)
  have hc (z : ℂ) (hx : z ∈ closedBall (G 0) δ) :=
    hz ε he hed z (hsub hx) (hw z (hball hx))
  have hne : W (G 0) ≠ 0 := (hc _ (mem_closedBall_self hp)).1
  have hlog : LogControl W (G 0) δ ((2 : ℝ) ^ m / ε) :=
    ⟨hp, by positivity, h.analytic.mono hsub, fun z hx => (hc z hx).2⟩
  have hsmall : 2 * ((2 : ℝ) ^ m / ε) * δ ≤ θ :=
    (mul_le_mul_of_nonneg_left hh (by positivity)).trans ht.variation
  have hτ : ‖step G W‖ ≤ (1 / 2 : ℝ) ^ m := by
    rw [step, norm_div, div_le_iff₀ (norm_pos_iff.mpr hg.scale)]
    exact ((h.small _ hG).trans ht.decay).trans (mul_le_mul_of_nonneg_left hb.1 (by positivity))
  obtain ⟨hrel, U, V, hpq⟩ := hg.make_pair (P := P) (Q := Q) hlog hsmall hne
    (hτ.trans ht.inside) (fun _ hx => h.comparison _ (hsub (hg.image hx)))
  exact ⟨w, U, V, hg, hne, hB.real_step h₀ h.real w, hτ, hrel, hpq⟩

/-- The suffix length multiplier is independent of the comparison pair
and of its position in the sequence. -/
theorem uniform_choice (hB : Blocks B Ω σ ρ D) (hS : Separated B J σ d)
    (hR : 0 < R) (hr : 0 < r) (hroom : ∀ x ∈ J, closedBall x r ⊆ Ω)
    (ha : 0 < |a|) (ha' : |a| < 1) (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ k : ℕ, 0 < k ∧ Tendsto (zoomError (|a| ^ k) σ d R D) atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ P Q W, Controlled P Q W Ω J d q m →
        ∃ (w : Fin m → Bool) (U V : ℂ → ℂ),
          ConstantStep P Q W (zoomWord B (a ^ k) m w) U V R
            (zoomError (|a| ^ k) σ d R D m) m := by
  obtain ⟨k, hk, hL, hL'⟩ := linear_power ha ha' hS.positive
  refine ⟨k, hk, zoomError_limit hL hL' hS.small, ?_⟩
  filter_upwards [ready_eventually hL hL' hS.small hS.distinct hR hr hB.distortion hq hq']
    with m hm P Q W h
  exact h.select hB hS hR hr hroom (by rw [abs_pow]; exact hL)
    (by rw [abs_pow]; exact hm)

end AnalyticOverlaps.Field
