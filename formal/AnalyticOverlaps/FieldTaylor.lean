import AnalyticOverlaps.FieldLimit

/-!
# The degree-two alternative

A field has an analytic Taylor remainder on a neighborhood of the
origin. Three coefficient extractions leave either a zero germ or a
monomial of degree at least three. The identity theorem propagates the
zero remainder to the entire connected domain.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Filter Set Topology

def QuadraticOn (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ b c d : ℝ, ∀ z ∈ Ω, f z = (b : ℂ) + c * z + d * z ^ 2

def AffineOn (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ b c : ℝ, ∀ z ∈ Ω, f z = (b : ℂ) + c * z

def ConstantOn (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ b : ℝ, ∀ z ∈ Ω, f z = (b : ℂ)

variable {Ω : Set ℂ} {G : Space} {a : ℝ} {n : ℕ} {f H : ℂ → ℂ}

lemma AllPolynomials.power_mem (h : AllPolynomials G) (n : ℕ) : power n ∈ G := by
  simpa [power] using h (Polynomial.monomial n 1)

namespace HolomorphicLie

/-- Remove a single homogeneous term without assuming convergence of
Taylor expansions on the full domain. -/
lemma peel (L : HolomorphicLie Ω G) (ha : Dilation G a)
    (hf : f ∈ G) (hh : AnalyticAt ℂ H 0)
    (hfac : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z ^ n * H z) :
    ∃ c : ℝ, c • power n ∈ G ∧ ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (f - c • power n) z = z ^ (n + 1) * K z := by
  obtain ⟨c, hc, hcG⟩ := L.initial_term ha hf hh hfac
  obtain ⟨K, hK, htail⟩ := hh.exists_eventuallyEq_sum_add_pow_mul 1
  have ht : ∀ᶠ z in 𝓝 (0 : ℂ), H z = H 0 + z * K z := by
    simpa [smul_eq_mul] using htail
  refine ⟨c, hcG, K, hK, ?_⟩
  filter_upwards [hfac, ht] with z hz hz'
  rw [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, hc, hz, hz', power, pow_succ]
  ring

/-- A nonzero analytic remainder of order at least three forces all
polynomial fields. -/
lemma vanish_high (L : HolomorphicLie Ω G) (ha : Dilation G a)
    (h0 : 0 ∈ Ω) (hΩ : IsPreconnected Ω) (hnf : ¬ AllPolynomials G)
    (hn : 3 ≤ n) (hf : f ∈ G) (hh : AnalyticAt ℂ H 0)
    (hfac : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z ^ n * H z) :
    EqOn f (fun _ => 0) Ω := by
  have hvan : ∀ᶠ z in 𝓝 (0 : ℂ), H z = 0 := by
    by_contra h
    obtain ⟨m, g, hg, hg0, he⟩ :=
      hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
    have hfg : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z ^ (n + m) * g z := by
      filter_upwards [hfac, he] with z hz hz'
      rw [hz, hz', sub_zero, smul_eq_mul, pow_add, mul_assoc]
    obtain ⟨c, hc, hcG⟩ := L.initial_term ha hf hg hfg
    have hc0 : c ≠ 0 := fun heq => hg0 (by rw [← hc, heq, Complex.ofReal_zero])
    exact hnf (L.allPolynomials_of_high (by omega) ((G.smul_mem_iff hc0).mp hcG))
  apply (L.analytic hf).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hΩ h0
  filter_upwards [hfac, hvan] with z hz hz'
  exact hz.trans (by rw [hz', mul_zero])

lemma coefficients (L : HolomorphicLie Ω G) (ha : Dilation G a)
    (h0 : 0 ∈ Ω) (hΩ : IsPreconnected Ω) (hnf : ¬ AllPolynomials G)
    (hf : f ∈ G) :
    ∃ b c d : ℝ, c • power 1 ∈ G ∧ d • power 2 ∈ G ∧
      ∀ z ∈ Ω, f z = (b : ℂ) + c * z + d * z ^ 2 := by
  have hf0 : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z ^ 0 * f z :=
    Eventually.of_forall fun z => by simp
  obtain ⟨b, hb, f₁, hf₁, h₁⟩ := L.peel ha hf (L.analytic hf 0 h0) hf0
  have hg₁ := G.sub_mem hf hb
  obtain ⟨c, hc, f₂, hf₂, h₂⟩ := L.peel ha hg₁ hf₁ h₁
  have hg₂ := G.sub_mem hg₁ hc
  obtain ⟨d, hd, f₃, hf₃, h₃⟩ := L.peel ha hg₂ hf₂ h₂
  have hvan := L.vanish_high ha h0 hΩ hnf le_rfl (G.sub_mem hg₂ hd) hf₃ h₃
  refine ⟨b, c, d, hc, hd, ?_⟩
  intro z hz
  have heq := hvan hz
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, power, pow_zero, mul_one] at heq
  rw [sub_eq_zero] at heq
  rw [← heq]
  ring

theorem quadratic (L : HolomorphicLie Ω G) (ha : Dilation G a)
    (h0 : 0 ∈ Ω) (hΩ : IsPreconnected Ω) (hnf : ¬ AllPolynomials G)
    (hf : f ∈ G) : QuadraticOn Ω f := by
  obtain ⟨b, c, d, _, _, heq⟩ := L.coefficients ha h0 hΩ hnf hf
  exact ⟨b, c, d, heq⟩

theorem affine (L : HolomorphicLie Ω G) (ha : Dilation G a)
    (h0 : 0 ∈ Ω) (hΩ : IsPreconnected Ω) (h2 : power 2 ∉ G)
    (hf : f ∈ G) : AffineOn Ω f := by
  have hnf : ¬ AllPolynomials G := fun h => h2 (h.power_mem 2)
  obtain ⟨b, c, d, _, hd, heq⟩ := L.coefficients ha h0 hΩ hnf hf
  have hd0 : d = 0 :=
    by_contra fun h => h2 ((G.smul_mem_iff h).mp hd)
  exact ⟨b, c, by simpa [hd0] using heq⟩

theorem constant (L : HolomorphicLie Ω G) (ha : Dilation G a)
    (h0 : 0 ∈ Ω) (hΩ : IsPreconnected Ω) (h1 : power 1 ∉ G)
    (hf : f ∈ G) : ConstantOn Ω f := by
  have hnf : ¬ AllPolynomials G := fun h => h1 (h.power_mem 1)
  obtain ⟨b, c, d, hc, hd, heq⟩ := L.coefficients ha h0 hΩ hnf hf
  have hc0 : c = 0 :=
    by_contra fun h => h1 ((G.smul_mem_iff h).mp hc)
  have hd0 : d = 0 :=
    by_contra fun h => h1 (L.lower_power ((G.smul_mem_iff h).mp hd))
  exact ⟨b, by simpa [hc0, hd0] using heq⟩

end HolomorphicLie
end AnalyticOverlaps.Field
