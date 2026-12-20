import AnalyticOverlaps.FieldAmbient

/-!
# Continuity and the bracket identity for pullback

A holomorphic self-map without critical points acts contravariantly on
fields. The pullback is continuous for uniform convergence on compact
sets. These facts will be applied to the generated closed Lie algebra.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Filter Topology

variable {Ω K : Set ℂ} {F H W V : ℂ → ℂ}

lemma Branch.pullback_deriv (hF : Branch Ω F) (hw : AnalyticOnNhd ℂ W Ω)
    {z : ℂ} (hz : z ∈ Ω) :
    deriv (pullback F W) z =
      deriv W (F z) + W (F z) * deriv (inverseDerivative F) z := by
  have hA : DifferentiableAt ℂ (inverseDerivative F) z :=
    (hF.analytic z hz).deriv.differentiableAt.inv (hF.noncritical z hz)
  have hd := ((hw (F z) (hF.maps hz)).differentiableAt.hasDerivAt.comp z
    (hF.analytic z hz).differentiableAt.hasDerivAt).mul hA.hasDerivAt
  change HasDerivAt (pullback F W) _ z at hd
  rw [hd.deriv, mul_assoc, inverseDerivative, mul_inv_cancel₀ (hF.noncritical z hz), mul_one]
  rfl

lemma Branch.pullback_bracket (hF : Branch Ω F)
    (hw : AnalyticOnNhd ℂ W Ω) (hv : AnalyticOnNhd ℂ V Ω) :
    EqOn (bracket (pullback F W) (pullback F V)) (pullback F (bracket W V)) Ω := by
  intro z hz
  rw [bracket, hF.pullback_deriv hv hz, hF.pullback_deriv hw hz]
  simp only [pullback, bracket]
  ring

lemma Branch.pullback_inverseDerivative (hF : Branch Ω F) (hH : Branch Ω H) :
    EqOn (inverseDerivative (H ∘ F)) (pullback F (inverseDerivative H)) Ω := by
  intro z hz
  have hd := (hH.analytic _ (hF.maps hz)).differentiableAt.hasDerivAt.comp z
    (hF.analytic z hz).differentiableAt.hasDerivAt
  simp only [inverseDerivative, pullback, hd.deriv]
  rw [mul_inv_rev, mul_comm]

lemma Branch.compact_limit (hF : Branch Ω F) {f : ℕ → ℂ → ℂ}
    (hconv : ∀ S, IsCompact S → S ⊆ Ω → TendstoUniformlyOn f W atTop S)
    (hK : IsCompact K) (hsub : K ⊆ Ω) :
    TendstoUniformlyOn (fun i => pullback F (f i)) (pullback F W) atTop K := by
  have hFK := hK.image_of_continuousOn (hF.analytic.continuousOn.mono hsub)
  have ht := hconv (F '' K) hFK (image_subset_iff.mpr (fun _ hz => hF.maps (hsub hz)))
  have hc : ContinuousOn (inverseDerivative F) Ω :=
    (hF.analytic.deriv.inv hF.noncritical).continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hsub)
  have hb : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht (ε / max B 1) (div_pos hε hb)] with i hi
  intro z hz
  have h₁ := hi (F z) (mem_image_of_mem _ hz)
  have h₂ : ‖(deriv F z)⁻¹‖ ≤ max B 1 := (hB z hz).trans (le_max_left _ _)
  rw [pullback, pullback, dist_eq_norm, ← sub_mul, norm_mul, ← dist_eq_norm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ dist_nonneg)
    ((lt_div_iff₀ hb).mp h₁)

/-- Fields in a subspace whose pullbacks still belong to it. -/
def tested (G : Space) (F : ℂ → ℂ) : Space where
  carrier := {W | W ∈ G ∧ pullback F W ∈ G}
  zero_mem' := by
    refine ⟨G.zero_mem, ?_⟩
    rw [show pullback F 0 = 0 by funext z; simp [pullback]]
    exact G.zero_mem
  add_mem' := by
    intro f g hf hg
    refine ⟨G.add_mem hf.1 hg.1, ?_⟩
    rw [show pullback F (f + g) = pullback F f + pullback F g by
      funext z
      simp [pullback, add_mul]]
    exact G.add_mem hf.2 hg.2
  smul_mem' := by
    intro r f hf
    refine ⟨G.smul_mem r hf.1, ?_⟩
    have he : pullback F (r • f) = r • pullback F f := by
      funext z
      erw [pullback, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, Complex.real_smul,
        pullback, mul_assoc]
    erw [he]
    exact G.smul_mem r hf.2

variable {G : Space}

lemma mem_tested : W ∈ tested G F ↔ W ∈ G ∧ pullback F W ∈ G := Iff.rfl

lemma Branch.tested_closed (hF : Branch Ω F) (hc : CompactClosed Ω G) :
    CompactClosed Ω (tested G F) := by
  intro f g hf hconv
  exact ⟨hc f g (fun j => (hf j).1) hconv,
    hc (fun j => pullback F (f j)) _ (fun j => (hf j).2)
      (fun _ hK hs => hF.compact_limit hconv hK hs)⟩

lemma Branch.tested_lie (hF : Branch Ω F) (L : HolomorphicLie Ω G)
    (hi : inverseDerivative F ∈ G) : LieClosed (tested G F) where
  one := by
    refine ⟨L.one, ?_⟩
    convert hi using 1
    funext z
    simp [pullback, inverseDerivative, power]
  bracket_mem := by
    intro f g hf hg
    exact ⟨L.bracket_mem hf.1 hg.1, L.closed.congr (L.bracket_mem hf.2 hg.2)
      (hF.pullback_bracket (L.analytic hf.1) (L.analytic hg.1))⟩

end AnalyticOverlaps.Field
