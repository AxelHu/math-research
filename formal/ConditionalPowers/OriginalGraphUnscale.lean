import ConditionalPowers.OriginalGraphFiniteStep
import ConditionalPowers.OriginalStarNormalize
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalGraphUnscale
open OriginalGraphFiniteStep FibreMeasure
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [BorelSpace Y] in
/-- Normalization of each selected vertex law multiplies the finite product by precisely the appropriate power, including the no-pin configuration. -/
theorem power (μ:Measure Y) [IsFiniteMeasure μ] (c:ℝ≥0) (n:ℕ):
    config (c • μ) n=c^n • config μ n:=by
  classical
  change Measure.pi _=_
  apply Measure.pi_eq;intro U mU
  simp only [Measure.smul_apply,Measure.pi_pi,ENNReal.smul_def,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.coe_pow]
variable [FiniteDimensional ℝ Y]
/-- Recover the original, possibly unnormalized restriction used in the paper: both the initial-pin a.e. statement and the *actual* edge-conditioned probability are unchanged. -/
theorem law (ρ:Measure Y) [IsFiniteMeasure ρ] (c:ℝ≥0) (pos:0<c) [IsProbabilityMeasure (c • ρ)]
    {a n k:ℕ} (f:(Fin a→Y)→(Fin n→Y)→Fin k→ℝ) (mf:∀ p,Measurable (f p)) (t:ℝ)
    (h:∀ᵐ p ∂config (c • ρ) a,good (c • ρ) t (f p)):
    ∀ᵐ p ∂config ρ a,(config ρ n).map (f p)≪volume ∧
      ∀ᵐ y ∂(config ρ n).map (f p),exactLocal (condDistrib id (f p) (config ρ n) y) (n*t-k):=by
  letI:CompleteSpace Y:=FiniteDimensional.complete ℝ Y
  have sc:c⁻¹ • c • ρ=ρ:=by
    change ((c⁻¹:ℝ≥0):ℝ≥0∞) • ((c:ℝ≥0∞) • ρ)=ρ
    rw [smul_smul,ENNReal.coe_inv pos.ne',ENNReal.inv_mul_cancel (by exact_mod_cast pos.ne') ENNReal.coe_ne_top,one_smul]
  have back (j:ℕ):config ρ j=(c⁻¹)^j • config (c • ρ) j:=by
    simpa only [sc] using power (c • ρ) c⁻¹ j
  have ac:config ρ a≪config (c • ρ) a:=by rw [back];exact Measure.absolutelyContinuous_of_le_smul le_rfl
  filter_upwards [ac.ae_le h] with p hp
  have H:=OriginalStarNormalize.good (config (c • ρ) n) (c⁻¹^n) (f p) (mf p) volume hp.1 hp.2
  simpa only [←back] using H
#print axioms law
end ConditionalPowers.OriginalGraphUnscale
