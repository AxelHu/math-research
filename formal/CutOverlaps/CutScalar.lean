import CutOverlaps.CutFactor

/-! The scalar threshold input is written for a pair of
independent real variables on a positive event. Entropy
is in bits and already includes one factor of the event
mass. Each distance integral includes two. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Dictionary.Narrow
open Cells

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]

def Scalar (μ : Measure Ω) (c : ℝ) :=
  ∀ C, 0 < μ.real C → ∀ U V : Ω → ℝ, apart μ C U V →
    ∀ a w : ℝ, 0 < w → ∃ t ∈ Icc a (a+w),
      w*μ.real C*entropy μ C (test {x | U x ≤ t}) (label (fun x => U x + V x)) ≤
        c*Real.sqrt (spread μ C U * spread μ C V)

variable {μ : Measure Ω} [IsFiniteMeasure μ] {c : ℝ} {m : ℕ}

theorem cost (s : Scalar μ c) (nn : 0 ≤ c) (B : Fin m → Bill Ω)
    (C : Set Ω) (n : ℕ) (i : Fin m) (U V : Ω → ℝ) (ind : apart μ C U V)
    (Y : Cells Ω) (reads : Y.refines (label (fun x => U x + V x)))
    (first : (2:ℝ)^n*spread μ C U ≤ 2*μ.real C*B i C)
    (rest : (2:ℝ)^n*spread μ C V ≤ 2*μ.real C*∑ j ∈ Finset.univ.erase i, B j C)
    (a : ℝ) :
    ∃ t ∈ Icc a (a+size n/3),
      entropy μ C (test {x | U x ≤ t}) Y ≤ 24*c*pairs B C := by
  have width : 0 < size n / 3 :=
    div_pos (div_pos (Phase.period_pos n) (by norm_num)) (by norm_num)
  rcases (show 0 ≤ μ.real C from measureReal_nonneg).eq_or_lt with empty|pos
  · refine ⟨a,⟨le_rfl,le_add_of_nonneg_right width.le⟩,(cheap μ Y C _).trans ?_⟩
    change μ.real C ≤ _
    rw [←empty]
    exact mul_nonneg (by positivity) ((pairs B).nn C)
  obtain ⟨t,where_t,h⟩ := s C pos U V ind a _ width
  exact ⟨t,where_t,(entropy_mono μ (Set.toFinite C).measurableSet _ reads).trans
    (from_threshold B C i n (spread_nn μ C V) pos nn first rest h)⟩

end CutOverlaps.Dictionary.Narrow
