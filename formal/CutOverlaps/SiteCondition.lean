import CutOverlaps.SiteContinuity

/-! Uniform conditioning on a fixed, positive-mass gate.
Draw locations and derivative word lengths may vary freely. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : ι → Measure Ω}

theorem FamilyAC.conditioned [∀ i, IsProbabilityMeasure (ν i)] (ac : FamilyAC μ ν)
    {E : ι → Set Ω} (me : ∀ i, MeasurableSet (E i))
    {c : ℝ} (pc : 0 < c) (mass : ∀ i, c ≤ (ν i).real (E i)) :
    FamilyAC μ (fun i => ProbabilityTheory.cond (ν i) (E i)) := by
  intro ε pos
  obtain ⟨δ,live,small⟩ := ac _ (mul_pos pos pc)
  refine ⟨δ,live,?_⟩
  intro i B mB bound
  rw [Grid.conditional_real _ (me i),div_le_iff₀ (pc.trans_le (mass i))]
  exact (measureReal_mono inter_subset_right).trans ((small i B mB bound).trans
    (mul_le_mul_of_nonneg_left (mass i) pos.le))

namespace Guarded
open Angles

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    {m k : ℕ} {c : ℕ → ℕ → ℤ} {S : ℕ → Set (Path A)}
    {κ : ℝ} (p : Process A)

def site (p : Process A) (c : ℕ → ℤ) (k : ℕ) (S : Set (Path A)) (n : ℕ) (H : Word A m) :=
  ProbabilityTheory.cond (testLaw p c k S n) (cylinder n H)

theorem uniform_site [Fintype A] (H : Word A m) (hp : p.Positive)
    (meas : ∀ n, MeasurableSet (S n)) (pos : 0 < κ)
    (large : ∀ n, κ ≤ (p.reference (c n) (k+1)).real (S n))
    (gate : ∀ n : ℕ, wordProb p H ≤ (testLaw p (c n) k (S n) n).real (cylinder n H)) :
    FamilyAC p.law (fun n => site p (c n) k (S n) n H) := by
  letI := selected_probability p c (k+1) S pos large
  have uniform := experiments p id (selected_ac p c (k+1) S pos meas large)
  exact uniform.conditioned (fun n => cylinder_measurable n H)
    (show 0 < wordProb p H from p.cylinder_pos hp H) gate

end Guarded
end CutOverlaps
