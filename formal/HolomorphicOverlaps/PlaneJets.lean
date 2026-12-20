import HolomorphicOverlaps.PlaneLimit

/-!
# Two nonzero jets from a single non-affine branch

For P = 1 / g' the centered field R = (g - g(0)) P satisfies
R' = 1 + (g - g(0)) P'. Its second derivative at zero is g'(0) P'(0).
This avoids selecting between two possible quadratic coefficients.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter Topology

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι} {μ : ℂ}
  {G : Space} {F : ℂ → ℂ}

lemma germ_tail (ha : AnalyticAt ℂ F 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), F z = F 0 + z * H z) ∧
      deriv F 0 = H 0 ∧ deriv (deriv F) 0 = 2 * deriv H 0 := by
  obtain ⟨H, hh, htail⟩ := ha.exists_eventuallyEq_sum_add_pow_mul 1
  have he : F =ᶠ[𝓝 (0:ℂ)] fun z => F 0 + z * H z := by
    simpa [smul_eq_mul, EventuallyEq] using htail
  have hd : deriv F =ᶠ[𝓝 (0:ℂ)] fun z => H z + z * deriv H z := by
    filter_upwards [he.eventuallyEq_nhds, hh.eventually_analyticAt] with z hz hhz
    have h₁ := ((hasDerivAt_id' z).mul hhz.differentiableAt.hasDerivAt).const_add (F 0)
    rw [hz.deriv_eq]
    simpa only [one_mul] using h₁.deriv
  have h₂ := hh.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id' 0).mul hh.deriv.differentiableAt.hasDerivAt)
  refine ⟨H, hh, he, ?_, ?_⟩
  · simpa using hd.eq_of_nhds
  rw [hd.deriv_eq]
  simpa only [one_mul, zero_mul, add_zero, two_mul] using h₂.deriv

def centered (F : ℂ → ℂ) (z : ℂ) : ℂ := (F z - F 0) * inverseDerivative F z

lemma Regular.centered_second (h : Regular Ω F) (ho : IsOpen Ω) (h0 : 0 ∈ Ω)
    (hn : deriv (inverseDerivative F) 0 ≠ 0) :
    deriv (deriv (centered F)) 0 ≠ 0 := by
  have he : deriv (centered F) =ᶠ[𝓝 (0:ℂ)] fun z =>
      1 + (F z - F 0) * deriv (inverseDerivative F) z := by
    filter_upwards [ho.mem_nhds h0] with z hz
    have hd := ((h.analytic z hz).differentiableAt.hasDerivAt.sub_const (F 0)).mul
      (h.reciprocal z hz).differentiableAt.hasDerivAt
    change HasDerivAt (centered F) _ z at hd
    rw [hd.deriv, inverseDerivative, mul_inv_cancel₀ (h.noncritical _ hz)]
  have hd := (((h.analytic _ h0).differentiableAt.hasDerivAt.sub_const (F 0)).mul
    (h.reciprocal _ h0).deriv.differentiableAt.hasDerivAt).const_add 1
  erw [he.deriv_eq, hd.deriv, sub_self, zero_mul, add_zero]
  exact mul_ne_zero (h.noncritical _ h0) hn

lemma Chart.linear_field (h : Chart Ω φ f μ) (hG : CompactClosed Ω G)
    (hc : ∀ c : ℂ, Carries φ G (fun _ => c)) (hf : Carries φ G F)
    (ha : AnalyticAt ℂ F 0) (hn : deriv F 0 ≠ 0) : Carries φ G id := by
  obtain ⟨H, hh, he, hd, _⟩ := germ_tail ha
  have ht : ∀ᶠ z in 𝓝 (0:ℂ), F z - F 0 = z^1 * H z := by
    filter_upwards [he] with z hz
    rw [hz, pow_one, add_sub_cancel_left]
  have hv := h.extract hG (hf.sub (hc (F 0))) hh ht (hd ▸ hn)
  simpa only [pow_one, id_eq] using hv

lemma Chart.square_field (h : Chart Ω φ f μ) (hG : CompactClosed Ω G)
    (hc : ∀ c : ℂ, Carries φ G (fun _ => c)) (hid : Carries φ G id)
    (hf : Carries φ G F) (ha : AnalyticAt ℂ F 0) (hn : deriv (deriv F) 0 ≠ 0) :
    Carries φ G (fun z => z^2) := by
  obtain ⟨H, hh, he, _, hd⟩ := germ_tail ha
  obtain ⟨T, ht, he', hd', _⟩ := germ_tail hh
  have hne : T 0 ≠ 0 := by
    intro hx
    exact hn (by rw [hd, hd', hx, mul_zero])
  have hfac : ∀ᶠ z in 𝓝 (0:ℂ), F z - F 0 - H 0 * id z = z^2 * T z := by
    filter_upwards [he, he'] with z hz hz'
    rw [hz, hz', id_eq]
    ring
  exact h.extract hG ((hf.sub (hc (F 0))).sub (hid.scale (H 0))) ht hfac hne

end HolomorphicOverlaps
