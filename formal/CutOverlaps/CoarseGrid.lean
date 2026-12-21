import CutOverlaps.Presentation

/-! Given the report, one finite reading of the remaining point
bounds the number of possible coarse grid labels. Reading the
tail immediately after W is sufficient. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Phase
open Components Grid

theorem coarse_accuracy {N : ℕ} (big : 2 ≤ N) :
    tolerance (magnitude N / 2) + 2 * period (mid N + 2) ≤ period (mid N) := by
  have a : 4 ≤ magnitude N := le_trans (by norm_num [magnitude] : (4:ℝ) ≤ magnitude 2)
    (magnitude_mono big)
  have b : (mid N:ℝ) * 4 ≤ magnitude N := by
    unfold mid magnitude
    exact_mod_cast Nat.div_mul_le_self ((2:ℕ)^N) 4
  have h : tolerance (magnitude N / 2) ≤ period (mid N+1) := by
    apply tolerance_anti
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [a,b]
  linarith only [h,finer (mid N),finer (mid N+1)]

variable {A I X : Type*} [MeasurableSpace A] [MetricSpace X]
    [Fintype I] {f : A → Action X} {b N : ℕ} {F J : Cells (Path A)}

namespace Presentation

variable (s : Presentation f I) (θ : ℝ)

def tail (b N : ℕ) := Grid.moved (s.coding.cell θ (mid N+2)) b

theorem tail_later (b N : ℕ) (x : Path A) : later b ((s.tail θ b N).atPoint x) := by
  intro y z eq
  change shift b y ∈ (s.coding.cell θ (mid N+2)).atPoint (shift b x) ↔
    shift b z ∈ (s.coding.cell θ (mid N+2)).atPoint (shift b x)
  apply (s.coding.scales θ).future
  intro l hl
  exact eq _ (by omega)

theorem rough [CompactSpace X] (J : Cells (Path A)) (big : 2 ≤ N)
    (accurate : Accurate f b F (tolerance (magnitude N / 2))) :
    Cells.Lists (s.coding.cell θ (mid N)) (F.pair (J.pair (s.tail θ b N))) (count I) := by
  have h : s.coding.precision (F.pair (J.pair (s.tail θ b N))) 0 (period (mid N)) := by
    intro x y same i
    have d : dist (multiply f b x) (multiply f b y) ≤ tolerance (magnitude N / 2) := by
      rw [dist_comm]
      exact accurate y x same.1
    have last := Coding.within_of_cell (g := s.coding) (θ := θ)
      (x := shift b x) (y := shift b y) (k := mid N+2) same.2.2
    have near := s.lower _ _ _ (period_pos _).le last
    rw [Coding.shift_zero,Coding.shift_zero]
    refine (s.upper x y i).trans ?_
    rw [←s.word b x,←s.word b y]
    exact (dist_triangle _ ((multiply f b y).map (s.point (shift b x))) _).trans
      ((add_le_add ((Action.at_le _ _ _).trans d)
        (((multiply f b y).contracts _ _).trans near)).trans (coarse_accuracy big))
  have r := s.coding.lists θ h
  rw [Coding.moved_zero] at r
  exact r

end Presentation
end CutOverlaps.Phase
