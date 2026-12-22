import CutOverlaps.GroupGainPrefix
import CutOverlaps.GroupGainPair
import CutOverlaps.GroupGainHypothesis
import CutOverlaps.Forest

/-! Revealing the whole word leaves just the noise entropy.
Intermediate reductions are the sum of the profits on prefix cells. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
namespace CutOverlaps.GroupGain.Prefix
open Dictionary Cells Angles

variable {A Y : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y] {b : ℕ}
    (p : Process A) (μ : Measure Y) [IsProbabilityMeasure μ]
    (x : Y → ℤ) (s : Word A b → ℤ)

omit [MeasurableSingletonClass Y] [Finite Y] in
theorem nested {i j : ℕ} (h : i ≤ j) : (R A Y j).refines (R A Y i) :=
  fun _ _ e => shorter_prefix h e

def profile (i : ℕ) : ℝ := entropy (μ.prod p.law) univ (O x s) (R A Y i)

theorem decreasing : Antitone (profile p μ x s) :=
  fun _ _ h => entropy_mono _ MeasurableSet.univ _ (nested h)

theorem reduction {i j : ℕ} (h : i ≤ j) :
    profile p μ x s i - profile p μ x s j =
      ∑ V ∈ (R A Y i).parts, Step.profit (μ.prod p.law) (O x s) (R A Y j) V := by
  have e := Decision.entropy_rows (μ.prod p.law) (O x s) (R A Y i) (R A Y j)
  rw [Cells.pair_comm, absorbed (nested h)] at e
  unfold profile
  rw [Decision.entropy_base _ _ (R A Y i),e,← Finset.sum_sub_distrib]
  rfl

omit [MeasurableSingletonClass Y] [Finite Y] [MeasurableSingletonClass A] [Finite A] in
theorem project (b : ℕ) :
    MeasurePreserving (fun z : Y × Path A => (z.1, block 0 b z.2))
      (μ.prod p.law) (μ.prod (marginal p b)) :=
  (MeasurePreserving.id μ).prod
    (show MeasurePreserving (block 0 b) p.law (marginal p b) from
      ⟨measurable_block 0 b,rfl⟩)

theorem profile_zero : profile p μ x s 0 =
    Dictionary.price (μ.prod (marginal p b)) (fun z => x z.1 + s z.2) := by
  have r0 : R A Y 0 = blank _ := by
    apply Cells.ext
    intro z
    rw [blank_at]
    exact eq_univ_of_forall (fun t => show block 0 0 t.2 = block 0 0 z.2 from
      Subsingleton.elim _ _)
  rw [profile, r0]
  have mp := project p μ b
  have h := read_entropy mp.measurable (μ.prod p.law)
    (label (fun z => x z.1 + s z.2)) (blank _)
  rw [mp.map_eq] at h
  exact h

theorem profile_end : profile p μ x s b = Dictionary.price μ x := by
  have mp := project p μ b
  have h := read_entropy mp.measurable (μ.prod p.law)
    (label (fun z => x z.1 + s z.2)) (label Prod.snd)
  rw [mp.map_eq, GroupGain.shift μ (marginal p b) x s] at h
  exact h

end CutOverlaps.GroupGain.Prefix
