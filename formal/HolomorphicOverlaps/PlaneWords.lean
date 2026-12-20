import AnalyticOverlaps.FieldFlow
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Holomorphic words without a real-axis hypothesis

The order of lists follows AnalyticOverlaps.Field.word. The first
letter acts first. In particular w ++ v acts by v after w.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter Topology

structure Regular (Ω : Set ℂ) (F : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F Ω
  maps : MapsTo F Ω Ω
  noncritical : ∀ z ∈ Ω, deriv F z ≠ 0

def PlaneAffine (Ω : Set ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ a b : ℂ, ∀ z ∈ Ω, F z = a * z + b

structure Chart {ι : Type*} (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (f : List ι) (μ : ℂ) : Prop where
  domain : IsOpen Ω
  connected : IsPreconnected Ω
  zero : 0 ∈ Ω
  letters : ∀ i, Regular Ω (φ i)
  linear : ∀ z ∈ Ω, word φ f z = μ * z
  nonreal : μ.im ≠ 0
  shrink : ‖μ‖ < 1
  moved : ∃ i, φ i 0 ≠ 0
  nonlinear : ∃ i, ¬ PlaneAffine Ω (φ i)

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι} {μ : ℂ}
  {F H : ℂ → ℂ}

lemma Regular.comp (hF : Regular Ω F) (hH : Regular Ω H) : Regular Ω (F ∘ H) where
  analytic := hF.analytic.comp hH.analytic hH.maps
  maps := hF.maps.comp hH.maps
  noncritical z hz := by
    have hd := (hF.analytic _ (hH.maps hz)).differentiableAt.hasDerivAt.comp z
      (hH.analytic _ hz).differentiableAt.hasDerivAt
    rw [hd.deriv]
    exact mul_ne_zero (hF.noncritical _ (hH.maps hz)) (hH.noncritical _ hz)

lemma Regular.words (h : ∀ i, Regular Ω (φ i)) (w : List ι) : Regular Ω (word φ w) := by
  induction w with
  | nil =>
    exact ⟨analyticOnNhd_id, mapsTo_id _, fun z _ => by simp [word]⟩
  | cons i w ih => exact ih.comp (h i)

lemma Regular.deriv_comp (hF : Regular Ω F) (hH : Regular Ω H) {z : ℂ} (hz : z ∈ Ω) :
    deriv (F ∘ H) z = deriv F (H z) * deriv H z :=
  ((hF.analytic _ (hH.maps hz)).differentiableAt.hasDerivAt.comp z
    (hH.analytic _ hz).differentiableAt.hasDerivAt).deriv

lemma Regular.reciprocal (hF : Regular Ω F) :
    AnalyticOnNhd ℂ (inverseDerivative F) Ω :=
  hF.analytic.deriv.inv hF.noncritical

namespace Chart

variable (h : Chart Ω φ f μ)
include h

lemma nonzero : μ ≠ 0 := fun he => h.nonreal (by rw [he, Complex.zero_im])

lemma regular (w : List ι) : Regular Ω (word φ w) := Regular.words h.letters w

lemma linear_deriv {z : ℂ} (hz : z ∈ Ω) : deriv (word φ f) z = μ := by
  have he : word φ f =ᶠ[𝓝 z] fun x => μ * x := by
    filter_upwards [h.domain.mem_nhds hz] with x hx
    exact h.linear x hx
  rw [he.deriv_eq]
  simpa using ((hasDerivAt_id' z).const_mul μ).deriv

lemma iterated (k : ℕ) :
    ∃ w : List ι, ∀ z ∈ Ω, word φ w z = μ^k * z := by
  induction k with
  | zero => exact ⟨[], by simp [word]⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨f ++ w, ?_⟩
    intro z hz
    rw [word_append, Function.comp_apply, hw _ ((h.regular f).maps hz),
      h.linear _ hz, pow_succ, mul_assoc]

end Chart
end HolomorphicOverlaps
