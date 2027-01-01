import PNSlopeLaw

/-! # The oscillatory integral controlled by the actual slope distribution -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory

namespace LocalPhase
variable {b k : ℕ} (G : LocalPhase b k) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]

theorem prod_resp (D : Noise b) :
    Integrable (fun z => G.response D (z.1+z.2)) μ :=
  (integrable_const (1:ℝ)).mono'
    ((G.response_cont D).comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => G.response_le D _))

theorem prod_signal : Integrable (fun z => G.signal (z.1+z.2)) μ :=
  (integrable_const (1:ℝ)).mono'
    (G.signal_cont.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => G.signal_le _))

def integral (G : LocalPhase b k) (μ : Measure (ℝ × ℝ)) :=
  ∫ z, G.signal (z.1+z.2) ∂μ

theorem comparison {a : ℝ} (hb : 1 < b) (ha : 0 < a) (P : Digits b a)
    (hi : ∀ᵐ y ∂(P.tail 0), y ∈ Set.Icc (0:ℝ) 1)
    (D : Noise b) (eq : D.phi = major a) (τ : Measure ℝ) [IsProbabilityMeasure τ] :
    ‖G.integral (τ.prod (P.tail 0))‖ ≤
      (∫ s, D.test k s ∂(G.law (τ.prod (P.tail 0)))) + G.error := by
  letI := P.prob 0
  have hv := G.prod_resp (τ.prod (P.tail 0)) D
  have hw := hv.integral_prod_left
  let H (z : ℝ) := ∫ x, G.response D (z+x) ∂(P.tail 0)
  have hs : Integrable (fun z => H z + G.error) τ :=
    hw.add (integrable_const _)
  rw [integral, integral_prod _ (G.prod_signal (τ.prod (P.tail 0))),
    G.integrate_law _ D eq,integral_prod _ hv]
  refine (norm_integral_le_of_norm_le hs
    (Filter.Eventually.of_forall (G.resample hb ha P hi D eq))).trans ?_
  have hhi : Integrable H τ := hw
  rw [integral_add hhi (integrable_const _)]
  simp [H]

end LocalPhase

end Normality
