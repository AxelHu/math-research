import CutOverlaps.AngleAcceptance

/-! Both probability estimates are obtained before endpoint
truncation. All test events are the compatibility events above,
intersected with the complement of the same flag. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype I] {b m l k : ℕ}
    {p : Process A} {c : ℕ → ℤ} {S : Set (Path A)} {β ε : ℝ}

def testLaw (p : Process A) (c : ℕ → ℤ) (k : ℕ) (S : Set (Path A)) (b : ℕ) :=
  experiment p b ((ProbabilityTheory.cond (p.reference c (k+1)) S).map future)

namespace Draw
open Phase

variable (s : Draw p c k S m l β) (d : Coding A I) (θ : ℝ) (M : ℕ)
    (u : Word A b) (H : Word A m) (e : Children p l β)

theorem payment (v : Word A b) :
    (testLaw p c k S b).real (s.accept d θ M u H e ∩ pairWord v H) =
      (testLaw p c k S b).real (pairWord v H) *
        ((angleLaw p c k S m l).prod p.law).real
          ((frame v H ⁻¹' matchSet d θ M u H e.inputs) \ s.screen.mark) := by
  rw [←s.accept_pull d θ M u H e v]
  exact proposal_law p s.first s.last s.measurable s.screened s.mass v H
    (s.accept_later d θ M u H e) (s.accept_measurable d θ M u H e)

theorem true_success :
    β * (testLaw p c k S b).real (pairWord u H) ≤
      (testLaw p c k S b).real (s.accept d θ M u H e ∩ pairWord u H) := by
  letI := s.probability
  rw [s.payment,mul_comm β]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  exact s.screen.true_mass s.nonneg s.mark_measurable
    (measurable_frame u H l match_measurable) (honest d θ M u H e)

theorem false_success (v : Word A b) (nn : 0 ≤ ε)
    (cost : s.ListedCells d θ M u H e v ε) :
    (testLaw p c k S b).real (s.accept d θ M u H e ∩ pairWord v H) ≤
      ε * (testLaw p c k S b).real (pairWord v H) := by
  letI := s.probability
  rw [s.payment,mul_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  exact s.screen.false_mass nn s.mark_measurable
    (measurable_frame v H l match_measurable) (s.listed d θ M u H e cost)

end Draw
end CutOverlaps.Angles
