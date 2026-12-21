import CutOverlaps.LagStarts

/-! The sampling arrangement used in the delay lemma.
There are 2m blocks of size 4n. All offsets are drawn,
and the first m starts are tested. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Lags

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]

structure Batch (p : Process A) (X : Type*) [MeasurableSpace X] where
  n : ℕ
  m : ℕ
  width : 0 < n
  tests : 0 < m
  profile : Profile A n
  data : Experiment p (Draws.Space n m) X

namespace Batch
variable {p : Process A} (s : Batch p X)

def length := 8*s.n*s.m

def amount := (Draws.plan s.width s.m).cost s.data

def reward (τ : A → ℝ) := (Draws.plan s.width s.m).score s.data τ s.profile

def mean (τ : A → ℝ) := s.reward τ / s.m

theorem length_positive : 0 < (s.length:ℝ) := by
  have a := s.width
  have b := s.tests
  unfold length
  positivity

theorem size : (s.length:ℝ) = 8*((s.m:ℝ)*s.n) := by
  unfold length
  push_cast
  ring

theorem nonneg (τ : A → ℝ) : 0 ≤ s.mean τ := by
  refine div_nonneg (Finset.sum_nonneg ?_) (Nat.cast_nonneg _)
  intro u _
  apply mul_nonneg ((Draws.plan s.width s.m).nn u)
  exact integral_nonneg fun _ => (s.profile.score_bounds τ _ _ _).1

end Batch

omit [MeasurableSpace A] in
theorem pace [Finite A] {τ : A → ℝ} (positive : ∀ a, 0 < τ a) :
    ∃ K : ℕ, Pace τ K := by
  choose k high using fun a => exists_nat_gt (1 / τ a)
  obtain ⟨K,upper⟩ := (Set.finite_range k).bddAbove
  refine ⟨K,fun a => ?_⟩
  exact ((div_lt_iff₀ (positive a)).mp ((high a).trans_le
    (Nat.cast_le.mpr (upper (Set.mem_range_self a))))).le

end CutOverlaps.Lags
