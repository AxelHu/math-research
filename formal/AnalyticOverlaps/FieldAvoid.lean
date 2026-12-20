import AnalyticOverlaps.FieldScale
import AnalyticOverlaps.FieldPair

/-!
# From the logarithmic derivative estimate to a constant field

The finite zero list is the analytic input. Its location is arbitrary.
Everything after that input, including the binary choice, the two
normalized ratios and the two inverse branches, is quantitative.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

/-- Zero information and an exact near-identity comparison. -/
structure Controlled (P Q W : ℂ → ℂ) (Ω J : Set ℂ) (d q : ℝ) (m : ℕ) : Prop where
  real : RealOn Ω W
  analytic : AnalyticOnNhd ℂ W Ω
  small : ∀ x ∈ J, ‖W x‖ ≤ q ^ (m * m)
  comparison : ∀ z ∈ Ω, P (z + W z) = Q z
  zeros : ∃ Z : Finset ℂ, Z.card < 2 ^ m ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ d → ∀ z ∈ Ω, (∀ r ∈ Z, ε ≤ dist z r) →
      W z ≠ 0 ∧ ‖deriv W z‖ ≤ ((2 : ℝ) ^ m / ε) * ‖W z‖

/-- The zoomed word before appending its outer letters. -/
def zoomWord (B : Bool → ℂ → ℂ) (a : ℝ) (m : ℕ) (w : Fin m → Bool) : ℂ → ℂ :=
  shrink (binary B m w) ((a : ℂ) ^ m)

def step (G W : ℂ → ℂ) : ℂ := W (G 0) / deriv G 0

structure ConstantStep (P Q W G U V : ℂ → ℂ) (R θ : ℝ) (m : ℕ) : Prop where
  zoom : Zoom G R θ (deriv G 0)
  nonzero : W (G 0) ≠ 0
  real : (step G W).im = 0
  decay : ‖step G W‖ ≤ (1 / 2 : ℝ) ^ m
  ratio : ∀ z ∈ closedBall 0 (2 * R), ‖W (G z) / W (G 0) - 1‖ ≤ θ
  pair : InversePair (P ∘ G) (Q ∘ G) U V R θ (step G W)

variable {Ω J : Set ℂ} {B : Bool → ℂ → ℂ} {σ d R D ρ r q θ a : ℝ} {m : ℕ}
variable {P Q W G U V : ℂ → ℂ}

lemma ConstantStep.step_ne (h : ConstantStep P Q W G U V R θ m) :
    step G W ≠ 0 := div_ne_zero h.nonzero h.zoom.scale

lemma zoomWord_zero (w : Fin m → Bool) :
    zoomWord B a m w 0 = binary B m w 0 := by simp [zoomWord, shrink]

lemma Blocks.deriv_zoom (h : Blocks B Ω σ ρ D) (h₀ : (0 : ℂ) ∈ Ω)
    (w : Fin m → Bool) :
    deriv (zoomWord B a m w) 0 = deriv (binary B m w) 0 * (a : ℂ) ^ m := by
  have hy : (a : ℂ) ^ m * 0 ∈ Ω := by simpa
  have hl : HasDerivAt (fun z : ℂ => (a : ℂ) ^ m * z) ((a : ℂ) ^ m) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).const_mul ((a : ℂ) ^ m)
  have ht := ((h.branch w).analytic _ hy).differentiableAt.hasDerivAt.comp 0 hl
  have ht' : HasDerivAt (zoomWord B a m w)
      (deriv (binary B m w) ((a : ℂ) ^ m * 0) * (a : ℂ) ^ m) 0 := ht
  simpa only [mul_zero] using ht'.deriv

lemma Blocks.real_step (h : Blocks B Ω σ ρ D) (h₀ : (0 : ℂ) ∈ Ω)
    (hw : RealOn Ω W) (w : Fin m → Bool) :
    (step (zoomWord B a m w) W).im = 0 := by
  have ha := h.branch w
  have h₁ : (W (binary B m w 0)).im = 0 := by
    simpa using (hw.comp ha.real ha.maps) 0 (by simpa using h₀)
  have h₂ : (deriv (binary B m w) 0).im = 0 := by
    simpa using (ha.real.deriv h.open_domain ha.analytic) 0 (by simpa using h₀)
  unfold step
  rw [zoomWord_zero, h.deriv_zoom h₀ w, ← Complex.ofReal_pow]
  simp [Complex.div_im, Complex.mul_im, h₁, h₂, -Complex.ofReal_pow]

lemma Blocks.zoom_bounds (h : Blocks B Ω σ ρ D) (h₀ : (0 : ℂ) ∈ Ω)
    (w : Fin m → Bool) :
    (σ * |a|) ^ m ≤ ‖deriv (zoomWord B a m w) 0‖ ∧
      ‖deriv (zoomWord B a m w) 0‖ ≤ |a| ^ m := by
  have hb := h.bounds w h₀
  rw [h.deriv_zoom h₀ w, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hρ : 0 ≤ ρ := h.positive.le.trans h.ordered
  exact ⟨mul_le_mul_of_nonneg_right hb.1 (by positivity),
    mul_le_of_le_one_left (by positivity) (hb.2.1.trans (pow_le_one₀ hρ h.upper.le))⟩

lemma Blocks.zoom (h : Blocks B Ω σ ρ D) (h₀ : (0 : ℂ) ∈ Ω)
    (hR : 0 < R) (ha : 0 < |a|) (hroom : closedBall (0 : ℂ) r ⊆ Ω)
    (hready : Ready σ d R r D |a| q θ m) (w : Fin m → Bool) :
    Zoom (zoomWord B a m w) R θ (deriv (zoomWord B a m w) 0) := by
  let u := (a : ℂ) ^ m
  have hn : ‖u‖ = |a| ^ m := by simp only [u, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  have hu : u ≠ 0 := norm_pos_iff.mp (hn.symm ▸ pow_pos ha m)
  have hsub : closedBall (0 : ℂ) (2 * R * ‖u‖) ⊆ Ω := by
    apply Subset.trans (closedBall_subset_closedBall _) hroom
    rw [hn]
    linarith [hready.room, mul_nonneg hR.le (pow_nonneg ha.le m)]
  have hA := h.branch w
  rw [h.deriv_zoom h₀ w]
  exact zoom_shrink hR hready.nonneg hready.small hu (hA.analytic.mono hsub)
    (hA.noncritical _ h₀) (h.logControl w (by positivity) hsub)
    (by rw [hn]; exact hready.distortion)

end AnalyticOverlaps.Field
