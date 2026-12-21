import CutOverlaps.SiteCondition

/-! Conditioning a derivative experiment on a fixed prefix H
leaves the preceding spelling probabilities unchanged, for
every length and every spelling including null atoms. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles.Draw
open Grid Guarded Phase

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K]
    {p : Process A} {n k m l M : ℕ} {c : ℕ → ℤ} {S : Set (Path A)} {β ε : ℝ}
    (s : Draw p c k S m l β) (hp : p.Positive)

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
include s in
theorem sampled (n : ℕ) : IsProbabilityMeasure (testLaw p c k S n) := by
  letI := conditioned_prob s.mass
  haveI : IsProbabilityMeasure
      ((ProbabilityTheory.cond (p.reference c (k+1)) S).map CutOverlaps.future) :=
    Measure.isProbabilityMeasure_map measurable_future.aemeasurable
  unfold testLaw
  infer_instance

omit [Fintype A] in
include s in
theorem row_mass (u : Word A n) (H : Word A m) :
    (testLaw p c k S n).real (pairWord u H) = wordProb p u * wordProb p H := by
  have total := pair_price p s.first s.screened.after s.measurable s.mass u H
    (E := univ) (fun _ _ _ => Iff.rfl) MeasurableSet.univ
  letI := conditioned_prob s.mass
  simpa only [univ_inter,preimage_univ,probReal_univ,mul_one] using total

include s in
theorem gate_mass (n : ℕ) (H : Word A m) :
    (testLaw p c k S n).real (cylinder n H) = wordProb p H := by
  letI := s.sampled n
  have total := (words A n).mass_sum p.law MeasurableSet.univ
  simp only [univ_inter,probReal_univ] at total
  rw [←(words A n).mass_sum _ (cylinder_measurable n H)]
  conv_rhs => rw [←one_mul (wordProb p H),←total,Finset.sum_mul]
  refine Finset.sum_congr rfl fun U h => ?_
  obtain ⟨x,rfl⟩ := (words A n).represented h
  rw [inter_comm]
  exact s.row_mass (block 0 n x) H

include s hp in
theorem site_prob (n : ℕ) (H : Word A m) : IsProbabilityMeasure (site p c k S n H) := by
  letI := s.sampled n
  apply conditioned_prob
  rw [s.gate_mass n H]
  exact p.cylinder_pos hp H

include s hp in
theorem site_same (n : ℕ) (H : Word A m) {U : Set (Path A)} (mem : U ∈ (words A n).parts) :
    site p c k S n H U = p.law U := by
  letI := s.site_prob hp n H
  letI := s.sampled n
  obtain ⟨x,rfl⟩ := (words A n).represented mem
  suffices (site p c k S n H).real (wordEvent (block 0 n x)) =
      p.law.real (wordEvent (block 0 n x)) by
    have eq := congrArg ENNReal.ofReal this
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at eq
    exact eq
  rw [site,conditional_real _ (cylinder_measurable n H),s.gate_mass n H,inter_comm]
  exact (congrArg (· / wordProb p H) (s.row_mass (block 0 n x) H)).trans
    (mul_div_cancel_right₀ _ (show 0 < wordProb p H from p.cylinder_pos hp H).ne')

end CutOverlaps.Angles.Draw
