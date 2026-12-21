import CutOverlaps.LagReadings

/-! Integrate the pathwise bound under each realization
of the sampled positions. Only the marginal law of the
path is needed, together with the mean exceptional size. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Lags.Experiment

variable {A X Ω : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSingletonClass A] [Finite A] {n : ℕ} {p : Process A}
    (e : Experiment p Ω X) (b : Profile A n) (τ : A → ℝ)

def amount (u : Ω) := ∫ z, ((e.levels u z).card:ℝ) ∂e.law u

def value (u : Ω) (S : Finset ℕ) :=
  ∫ z, score (b.row τ (e.path u z)) S (e.levels u z) ∂e.law u

theorem integrable_score (u : Ω) (S : Finset ℕ) :
    Integrable (fun z => score (b.row τ (e.path u z)) S (e.levels u z)) (e.law u) := by
  letI := e.prob u
  have meas := b.score_measurable τ S (e.source u).measurable (e.fibers u)
  refine Integrable.of_bound meas.aestronglyMeasurable ((S.card:ℝ)*n) ?_
  filter_upwards with z
  have h := b.score_bounds τ S (e.path u z) (e.levels u z)
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem bound (u : Ω) (S : Finset ℕ) {L : ℝ} (pos : 0 < L) :
    e.value b τ u S ≤ e.amount u * L + ∫ x, b.charge τ S L x ∂p.law := by
  have mp := e.source u
  have ok := b.integrable_charge p τ S pos
  refine le_trans (integral_mono (e.integrable_score b τ u S)
    (((e.finite u).mul_const L).add (mp.integrable_comp_of_integrable ok))
    (fun z => b.bound S (e.levels u z) τ (e.path u z) pos)) ?_
  simp only [Pi.add_apply]
  rw [integral_add ((e.finite u).mul_const L) (mp.integrable_comp_of_integrable ok),integral_mul_const]
  have law : (∫ z, b.charge τ S L (e.path u z) ∂e.law u) =
      ∫ x, b.charge τ S L x ∂p.law := by
    conv_rhs => rw [←mp.map_eq]
    exact (integral_map mp.measurable.aemeasurable
      (by rw [mp.map_eq]; exact ok.aestronglyMeasurable)).symm
  exact le_of_eq (congrArg (_ + ·) law)

end CutOverlaps.Lags.Experiment
