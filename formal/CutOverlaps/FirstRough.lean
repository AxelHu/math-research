import CutOverlaps.FirstSchedule

/-! A report with ordinary exponential accuracy yields a
uniformly bounded list of coarse readings given a finite
reading of the tail. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.First
open Components Grid Phase

theorem accuracy (v : ℕ) : period (v+1) + 2 * period (v+2) ≤ period v := by
  linarith only [Phase.finer v,Phase.finer (v+1)]

variable {A I X : Type*} [MeasurableSpace A] [MetricSpace X]
    [Fintype I] {f : A → Action X} {b v : ℕ} {F J : Cells (Path A)}

variable (s : Presentation f I) (θ : ℝ)

def tail (b v : ℕ) := Grid.moved (s.coding.cell θ (v+2)) b

theorem tail_later (b v : ℕ) (x : Path A) : later b ((tail s θ b v).atPoint x) := by
  intro y z eq
  change shift b y ∈ (s.coding.cell θ (v+2)).atPoint (shift b x) ↔
    shift b z ∈ (s.coding.cell θ (v+2)).atPoint (shift b x)
  apply (s.coding.scales θ).future
  intro l hl
  exact eq _ (by omega)

theorem rough [CompactSpace X] (J : Cells (Path A))
    (accurate : Accurate f b F (period (v+1))) :
    Cells.Lists (s.coding.cell θ v) (F.pair (J.pair (tail s θ b v))) (count I) := by
  have h : s.coding.precision (F.pair (J.pair (tail s θ b v))) 0 (period v) := by
    intro x y same i
    have d : dist (multiply f b x) (multiply f b y) ≤ period (v+1) := by
      rw [dist_comm]
      exact accurate y x same.1
    have last := Coding.within_of_cell (g := s.coding) (θ := θ)
      (x := shift b x) (y := shift b y) (k := v+2) same.2.2
    have near := s.lower _ _ _ (period_pos _).le last
    rw [Coding.shift_zero,Coding.shift_zero]
    refine (s.upper x y i).trans ?_
    rw [←s.word b x,←s.word b y]
    exact (dist_triangle _ ((multiply f b y).map (s.point (shift b x))) _).trans
      ((add_le_add ((Action.at_le _ _ _).trans d)
        (((multiply f b y).contracts _ _).trans near)).trans (accuracy v))
  have r := s.coding.lists θ h
  rw [Coding.moved_zero] at r
  exact r

end CutOverlaps.First
