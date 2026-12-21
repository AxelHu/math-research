import CutOverlaps.LagData

/-! Every shifted coupling has exactly the same product
cut law. This allows a simultaneous deterministic bound
inside a single integral. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Lags

variable {A : Type*} [MeasurableSpace A] (p : Process A)

theorem preserved (b j : ℕ) :
    MeasurePreserving (aligned (A := A) b j) (p.law.prod p.law) (joint p.law b) := by
  have m := (show Measurable (id : Path A → Path A) from measurable_id).prodMap (measurable_shift (A := A) (-(j:ℤ)))
  refine ⟨(measurable_splice _).comp m,?_⟩
  change (p.law.prod p.law).map (splice b ∘ Prod.map id (shift (-(j:ℤ)))) = _
  rw [←Measure.map_map (measurable_splice _) m,
    ←Measure.map_prod_map p.law p.law measurable_id (measurable_shift _),
    Measure.map_id,p.stationary]
  rfl

namespace Profile

variable [MeasurableSingletonClass A] [Finite A]
    {n K i : ℕ} {J : Finset ℕ} (b : Profile A n) {τ : A → ℝ}

def cost_mean (τ : A → ℝ) (i j : ℕ) :=
  ∫ x, b.pair τ x i j ∂joint p.law (i+n : ℕ)

theorem cost_mean_bounds (τ : A → ℝ) (i j : ℕ) :
    0 ≤ b.cost_mean p τ i j ∧ b.cost_mean p τ i j ≤ n := by
  refine ⟨integral_nonneg (fun _ => (b.cost_bounds _ _ _ _).1),?_⟩
  have le := integral_mono (b.integrable_pair τ (joint p.law (i+n : ℕ)) i j)
    (integrable_const (n:ℝ)) (fun _ => (b.cost_bounds _ _ _ _).2)
  simpa only [integral_const,probReal_univ,one_smul] using le

theorem remote (scale : Pace τ K) (late : ∀ j ∈ J, i+n ≤ j) :
    ∑ j ∈ J, b.cost_mean p τ i j ≤ (K:ℝ)*n*n := by
  let F (j : ℕ) (z : Path A × Path A) := b.pair τ (aligned (i+n) j z) i j
  have ok (j) : Integrable (F j) (p.law.prod p.law) :=
    (preserved p (i+n) j).integrable_comp_of_integrable (b.integrable_pair τ _ i j)
  have value (j : ℕ) : b.cost_mean p τ i j = ∫ z, F j z ∂p.law.prod p.law := by
    have mp := preserved p (i+n) j
    rw [cost_mean,←mp.map_eq,integral_map mp.measurable.aemeasurable
      (b.measurable_pair τ i j).aestronglyMeasurable]
  simp_rw [value]
  rw [←integral_finset_sum J (fun j _ => ok j)]
  have le := integral_mono (integrable_finset_sum J (fun j _ => ok j))
    (integrable_const ((K:ℝ)*n*n)) (b.simultaneous scale late)
  simpa only [integral_const,probReal_univ,one_smul] using le

end Profile
end CutOverlaps.Lags
