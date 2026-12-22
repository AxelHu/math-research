import PrimeEntropy.Shift.Binary

/-!
# Supporting lines for the entropy of a shifted mixture

Fix a crossover probability `θ` and a tangency point `r`, both in (0,1/2).
We prove the binary supporting-line form of Mrs Gerber's lemma. The proof
uses Rolle's theorem on the first derivative of the difference from the
line, and one sign change of the second derivative.

For a law on a nontrivial cycle the same line bounds the entropy of its
mixture with its unit translate. This includes input entropies above log 2.
-/

noncomputable section

open Real Set EntropySubgroups.Section

namespace PrimeEntropy.Shift

/-- The slope at binary input entropy `binEntropy r` of the binary
symmetric channel with crossover probability `θ`. -/
def gerberSlope (θ r : ℝ) : ℝ :=
  let w := θ + (1 - 2 * θ) * r
  (1 - 2 * θ) * log ((1 - w) / w) / log ((1 - r) / r)

private def out (θ x : ℝ) := θ + (1 - 2 * θ) * x
private def variance (x : ℝ) := x * (1 - x)
private def odds (x : ℝ) := log (1 - x) - log x

private def gap (θ σ x : ℝ) := binEntropy (out θ x) - σ * binEntropy x
private def grad (θ σ x : ℝ) := (1 - 2 * θ) * odds (out θ x) - σ * odds x
private def ratio (θ x : ℝ) :=
  (1 - 2 * θ) ^ 2 * variance x / variance (out θ x)
private def curvature (θ σ x : ℝ) := (σ - ratio θ x) / variance x

variable {θ σ r x : ℝ}

private lemma out_half (θ : ℝ) : out θ (1 / 2) = 1 / 2 := by
  unfold out
  ring

private lemma out_mem (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    out θ x ∈ Ioc (0 : ℝ) (1 / 2) := by
  have ha : 0 < 1 - 2 * θ := by linarith
  exact ⟨add_pos hθ (mul_pos ha hx.1),
    (add_le_add_right (mul_le_mul_of_nonneg_left hx.2 ha.le) θ).trans_eq (out_half θ)⟩

private lemma variance_pos (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) : 0 < variance x :=
  mul_pos hx.1 (by linarith [hx.2])

private lemma variance_out (θ x : ℝ) :
    variance (out θ x) = variance θ + (1 - 2 * θ) ^ 2 * variance x := by
  unfold variance out
  ring

private lemma ratio_mono (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    MonotoneOn (ratio θ) (Ioc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have hu : variance x ≤ variance y := by
    unfold variance
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1 - x - y by linarith [hx.2, hy.2])]
  have hc := variance_pos (show θ ∈ Ioc (0 : ℝ) (1 / 2) from ⟨hθ, hθ'.le⟩)
  apply (div_le_div_iff₀ (variance_pos (out_mem hθ hθ' hx))
    (variance_pos (out_mem hθ hθ' hy))).mpr
  rw [variance_out, variance_out]
  nlinarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (sq_nonneg (1 - 2 * θ))) hc.le]

private lemma out_deriv (θ x : ℝ) : HasDerivAt (out θ) (1 - 2 * θ) x := by
  simpa only [out, mul_one] using (((hasDerivAt_id' x).const_mul (1 - 2 * θ)).const_add θ)

private lemma odds_deriv (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    HasDerivAt odds (-1 / variance x) x := by
  have hp := hx.1
  have hq : 0 < 1 - x := by linarith [hx.2]
  convert (((hasDerivAt_id' x).const_sub 1).log hq.ne').sub
    ((hasDerivAt_id' x).log hp.ne') using 1
  unfold variance
  field_simp
  ring

private lemma binary_deriv (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    HasDerivAt binEntropy (odds x) x :=
  hasDerivAt_binEntropy hx.1.ne' (by linarith [hx.2])

private lemma gap_deriv (hθ : 0 < θ) (hθ' : θ < 1 / 2) (σ : ℝ)
    (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    HasDerivAt (gap θ σ) (grad θ σ x) x := by
  have he := (binary_deriv (out_mem hθ hθ' hx)).comp x (out_deriv θ x)
  convert he.sub ((binary_deriv hx).const_mul σ) using 1
  unfold grad
  ring

private lemma grad_deriv (hθ : 0 < θ) (hθ' : θ < 1 / 2) (σ : ℝ)
    (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    HasDerivAt (grad θ σ) (curvature θ σ x) x := by
  have hm := out_mem hθ hθ' hx
  have he := (odds_deriv hm).comp x (out_deriv θ x)
  convert (he.const_mul (1 - 2 * θ)).sub ((odds_deriv hx).const_mul σ) using 1
  have h := variance_pos hx
  have hv := variance_pos hm
  unfold curvature ratio
  field_simp
  ring

private lemma grad_zero (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hr : 0 < r) (hr' : r < 1 / 2) :
    grad θ (gerberSlope θ r) r = 0 := by
  have hw := out_mem hθ hθ' (show r ∈ Ioc (0 : ℝ) (1 / 2) from ⟨hr, hr'.le⟩)
  have hl : 0 < odds r := sub_pos.mpr (log_lt_log hr (by linarith))
  have he : gerberSlope θ r = (1 - 2 * θ) * odds (out θ r) / odds r := by
    change (1 - 2 * θ) * log ((1 - out θ r) / out θ r) / log ((1 - r) / r) = _
    rw [log_div (by linarith [hw.2]) hw.1.ne', log_div (by linarith) hr.ne']
    rfl
  rw [grad, he, div_mul_cancel₀ _ hl.ne', sub_self]

private lemma grad_half (θ σ : ℝ) : grad θ σ (1 / 2) = 0 := by
  rw [grad, out_half, odds]
  norm_num

/-- Rolle locates an interior point where the curvature vanishes. -/
private lemma pivot (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : grad θ σ r = 0) : ∃ c ∈ Ioo r (1 / 2), σ = ratio θ c := by
  have hd (x : ℝ) (hx : x ∈ Icc r (1 / 2)) :=
    grad_deriv hθ hθ' σ (show x ∈ Ioc (0 : ℝ) (1 / 2) from ⟨hr.trans_le hx.1, hx.2⟩)
  have hc : ContinuousOn (grad θ σ) (Icc r (1 / 2)) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_zero (f' := curvature θ σ) hr' hc
    (hs.trans (grad_half θ σ).symm) (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hv := variance_pos (show c ∈ Ioc (0 : ℝ) (1 / 2) from ⟨hr.trans hc'.1, hc'.2.le⟩)
  refine ⟨c, hc', sub_eq_zero.mp ?_⟩
  rw [curvature, div_eq_zero_iff] at he
  exact he.resolve_right hv.ne'

/-- In particular the tangent cannot gain on the identity beyond log 2. -/
theorem gerberSlope_lt_one (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hr : 0 < r) (hr' : r < 1 / 2) : gerberSlope θ r < 1 := by
  obtain ⟨c, hc, he⟩ := pivot hθ hθ' hr hr' (grad_zero hθ hθ' hr hr')
  have h := out_mem hθ hθ' (show c ∈ Ioc (0 : ℝ) (1 / 2) from ⟨hr.trans hc.1, hc.2.le⟩)
  rw [he, ratio, div_lt_one (variance_pos h), variance_out]
  exact lt_add_of_pos_left _ (variance_pos ⟨hθ, hθ'.le⟩)

private lemma grad_signs (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hr : 0 < r) (hr' : r < 1 / 2) (hs : grad θ σ r = 0) :
    (∀ x ∈ Ioo 0 r, grad θ σ x ≤ 0) ∧ (∀ x ∈ Ioo r (1 / 2), 0 ≤ grad θ σ x) := by
  obtain ⟨c, hc, he⟩ := pivot hθ hθ' hr hr' hs
  have hc0 := hr.trans hc.1
  have hcm : c ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hc0, hc.2.le⟩
  have hd {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) := grad_deriv hθ hθ' σ hy
  have hleft : Ioc (0 : ℝ) c ⊆ Ioc 0 (1 / 2) :=
    fun _ hx => ⟨hx.1, hx.2.trans hc.2.le⟩
  have hright : Icc c (1 / 2) ⊆ Ioc (0 : ℝ) (1 / 2) :=
    fun _ hx => ⟨hc0.trans_le hx.1, hx.2⟩
  have hi : MonotoneOn (grad θ σ) (Ioc 0 c) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _) (f' := curvature θ σ)
      (fun _ hx => (hd (hleft hx)).continuousAt.continuousWithinAt)
      (fun _ hx => (hd (hleft (interior_subset hx))).hasDerivWithinAt) ?_
    intro x hx
    have hxc := interior_subset hx
    have hx' := hleft hxc
    have h := ratio_mono hθ hθ' hx' hcm hxc.2
    exact div_nonneg (sub_nonneg.mpr (h.trans_eq he.symm)) (variance_pos hx').le
  have hj : AntitoneOn (grad θ σ) (Icc c (1 / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (f' := curvature θ σ)
      (fun _ hx => (hd (hright hx)).continuousAt.continuousWithinAt)
      (fun _ hx => (hd (hright (interior_subset hx))).hasDerivWithinAt) ?_
    intro x hx
    have hxc := interior_subset hx
    have hx' := hright hxc
    have h := ratio_mono hθ hθ' hcm hx' hxc.1
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he.trans_le h)) (variance_pos hx').le
  have hrm : r ∈ Ioc (0 : ℝ) c := ⟨hr, hc.1.le⟩
  constructor
  · intro x hx
    exact (hi ⟨hx.1, hx.2.le.trans hc.1.le⟩ hrm hx.2.le).trans_eq hs
  intro x hx
  rcases le_total x c with h | h
  · exact hs.symm.trans_le (hi hrm ⟨hr.trans hx.1, h⟩ hx.1.le)
  exact (grad_half θ σ).symm.trans_le (hj ⟨h, hx.2.le⟩ ⟨hc.2.le, le_rfl⟩ hx.2.le)

private lemma gap_min (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : grad θ σ r = 0) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    gap θ σ r ≤ gap θ σ x := by
  have hd {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) := gap_deriv hθ hθ' σ hy
  have hc : Continuous (gap θ σ) := by unfold gap out; fun_prop
  obtain ⟨hL, hR⟩ := grad_signs hθ hθ' hr hr' hs
  rcases le_total x r with h | h
  · have ha : AntitoneOn (gap θ σ) (Icc 0 r) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
        (f' := grad θ σ) ?_ ?_
      · intro y hy
        rw [interior_Icc] at hy
        exact (hd ⟨hy.1, hy.2.le.trans hr'.le⟩).hasDerivWithinAt
      rw [interior_Icc]
      exact hL
    exact ha ⟨hx.1, h⟩ ⟨hr.le, le_rfl⟩ h
  have hm : MonotoneOn (gap θ σ) (Icc r (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
      (f' := grad θ σ) ?_ ?_
    · intro y hy
      rw [interior_Icc] at hy
      exact (hd ⟨hr.trans hy.1, hy.2.le⟩).hasDerivWithinAt
    rw [interior_Icc]
    exact hR
  exact hm ⟨le_rfl, hr'.le⟩ ⟨h, hx.2⟩ h

/-- Supporting lines to the binary symmetric channel as a function of input entropy. -/
theorem gerber_tangent (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hr : 0 < r) (hr' : r < 1 / 2)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    gerberSlope θ r * binEntropy x + binEntropy (θ + (1 - 2 * θ) * r) -
      gerberSlope θ r * binEntropy r ≤ binEntropy (θ + (1 - 2 * θ) * x) := by
  have he := gap_min hθ hθ' hr hr' (grad_zero hθ hθ' hr hr') ⟨hx, hx'⟩
  unfold gap out at he
  linarith

/-- Beyond binary input entropy the same tangent lies below the identity. -/
theorem gerber_tangent_high (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hr : 0 < r) (hr' : r < 1 / 2)
    {t : ℝ} (ht : log 2 ≤ t) :
    gerberSlope θ r * t + binEntropy (θ + (1 - 2 * θ) * r) -
      gerberSlope θ r * binEntropy r ≤ t := by
  have he := gerber_tangent hθ hθ' hr hr' (x := 1 / 2) (by norm_num) le_rfl
  rw [show θ + (1 - 2 * θ) * (1 / 2) = 1 / 2 by ring, one_div, binEntropy_two_inv] at he
  linarith [mul_nonneg (sub_nonneg.mpr (gerberSlope_lt_one hθ hθ' hr hr').le)
    (sub_nonneg.mpr ht)]

/-- Any permutation moving every atom works. For binary-range entropy,
choose a binary input with exactly the given entropy. Above this range
ordinary concavity is sufficient. -/
theorem perm_tangent {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsLaw P)
    (e : Equiv.Perm α) (he : ∀ x, e x ≠ x)
    (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hr : 0 < r) (hr' : r < 1 / 2) :
    gerberSlope θ r * H P + binEntropy (θ + (1 - 2 * θ) * r) -
      gerberSlope θ r * binEntropy r ≤ H (mix θ P (P ∘ e)) := by
  have hθ1 : θ ≤ 1 := by linarith
  rcases le_total (H P) (log 2) with h | h
  · have h₀ : binEntropy 0 ≤ H P := by
      simpa only [Finset.sum_empty] using binEntropy_mass_le hP ∅
    have h₁ : H P ≤ binEntropy (1 / 2) := by simpa only [one_div, binEntropy_two_inv]
    obtain ⟨x, hx, heq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      binEntropy_continuous.continuousOn (show H P ∈ Icc _ _ from ⟨h₀, h₁⟩)
    obtain ⟨a, ha⟩ := exists_heavy_atom hP hx.1 hx.2 heq.ge
    have hb := perm_binary_gain hP e hθ.le hθ1 hx.2 ha (he a)
    have hg := gerber_tangent hθ hθ' hr hr' hx.1 hx.2
    rw [show x + (1 - 2 * x) * θ = θ + (1 - 2 * θ) * x by ring, heq] at hb
    rw [heq] at hg
    linarith
  refine (gerber_tangent_high hθ hθ' hr hr' h).trans ?_
  have hp := pinsker hP (isLaw_perm hP e) hθ.le hθ1 ∅
  rw [H_perm] at hp
  simp only [Finset.sum_empty, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hp
  linarith

/-- The global tangent bound for a unit shift on any nontrivial cycle. -/
theorem shiftOne_tangent {n : ℕ} [NeZero n] [Nontrivial (ZMod n)]
    {T : ZMod n → ℝ} (hT : IsLaw T)
    (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hr : 0 < r) (hr' : r < 1 / 2) :
    gerberSlope θ r * H T + binEntropy (θ + (1 - 2 * θ) * r) -
      gerberSlope θ r * binEntropy r ≤ H (mix θ T (shiftOne T)) := by
  refine perm_tangent hT (Equiv.subRight 1) ?_ hθ hθ' hr hr'
  intro x
  change x - 1 ≠ x
  simp

end PrimeEntropy.Shift
