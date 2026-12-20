import AnalyticOverlaps.FieldSchroeder

/-!
# Global injectivity and absence of critical points

The two orbits used in the injectivity proof can approach one
another arbitrarily fast. The divided difference remains nonzero
when both approach the center, even on the diagonal.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

variable {Ω : Set ℂ} {F : ℂ → ℂ} {c a z : ℂ} {ρ : ℝ}

namespace Attractor

lemma injective_orbit (h : Attractor Ω F c a ρ) (hi : InjOn F Ω) (n : ℕ) :
    InjOn (F^[n]) Ω := by
  induction n with
  | zero => exact injOn_id _
  | succ n ih =>
    rw [iterate_succ']
    exact hi.comp ih (h.maps.iterate n)

theorem coordinate_inj (h : Attractor Ω F c a ρ) (hi : InjOn F Ω) :
    InjOn (koenigs F c a) Ω := by
  intro x hx y hy heq
  have ht := fixed_dslope_tendsto h.coordinate_analytic h.domain h.center
    (h.approaches hx) (h.approaches hy)
  rw [h.normalized] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))).exists
  apply h.injective_orbit hi n hx hy
  have he := sub_smul_dslope (koenigs F c a) (F^[n] x) (F^[n] y)
  rw [smul_eq_mul, h.orbit_coordinate hy, h.orbit_coordinate hx, heq, sub_self] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)).symm

lemma derivative_rule (h : Attractor Ω F c a ρ) (hz : z ∈ Ω) :
    deriv (koenigs F c a) (F z) * deriv F z = a * deriv (koenigs F c a) z := by
  have he : koenigs F c a ∘ F =ᶠ[𝓝 z] fun y => a * koenigs F c a y :=
    mem_of_superset (h.domain.mem_nhds hz) (fun _ hy => h.linearizes hy)
  have h₁ := (h.coordinate_analytic _ (h.maps hz)).differentiableAt.hasDerivAt.comp z
    (h.analytic z hz).differentiableAt.hasDerivAt
  have h₂ := (h.coordinate_analytic z hz).differentiableAt.hasDerivAt.const_mul a
  exact h₁.deriv.symm.trans (he.deriv_eq.trans h₂.deriv)

theorem coordinate_regular (h : Attractor Ω F c a ρ) (hd : ∀ y ∈ Ω, deriv F y ≠ 0) :
    ∀ y ∈ Ω, deriv (koenigs F c a) y ≠ 0 := by
  intro y hy hzero
  have hv (n : ℕ) : deriv (koenigs F c a) (F^[n] y) = 0 := by
    induction n with
    | zero => exact hzero
    | succ n ih =>
      have hn := h.maps.iterate n hy
      have he := h.derivative_rule hn
      rw [ih, mul_zero] at he
      rw [iterate_succ_apply']
      exact (mul_eq_zero.mp he).resolve_right (hd _ hn)
  have ht := (h.coordinate_analytic.deriv c h.center).continuousAt.tendsto.comp
    (h.approaches hy)
  rw [h.normalized] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))).exists
  exact hn (hv n)

end Attractor
end AnalyticOverlaps.Field
