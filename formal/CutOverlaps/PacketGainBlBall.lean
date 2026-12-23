import CutOverlaps.PacketGainBlFamily

/-! Probability of the discarded projections. Condition only
on the exposed prefix when using an interval mass estimate. -/

noncomputable section
open Set Metric CutOverlaps MeasureTheory
namespace DistinctPressure.PacketGain.Localization
open Components Phase

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure X} {ν : Measure Y}
    {P : Y → unitInterval} {ε p w : ℝ}

def SmallBall (ν : Measure Y) (P : Y → unitInterval) (ε p : ℝ) :=
  ∀ z : ℝ, ν.real {y | dist (P y : ℝ) z < 2*ε} ≤ p

theorem SmallBall.outside [IsFiniteMeasure ν] (h : SmallBall ν P ε p) (S : Finset ℝ) :
    ν.real {y | ¬ Outside S ε (P y)} ≤ (S.card:ℝ)*p := by
  let A (z : ℝ) := {y | dist (P y : ℝ) z < 2*ε}
  have sub : {y | ¬ Outside S ε (P y)} ⊆ ⋃ z ∈ S, A z := by
    intro y hy
    change ¬ ∀ z ∈ S, 2*ε ≤ dist (P y:ℝ) z at hy
    push Not at hy
    obtain ⟨z,hz,h⟩ := hy
    exact Set.mem_iUnion₂.mpr ⟨z,hz,h⟩
  exact (measureReal_mono sub (measure_ne_top ν _)).trans ((measureReal_biUnion_finset_le S A).trans
    ((Finset.sum_le_sum (fun z _ => h z)).trans_eq (by simp)))

theorem SmallBall.after [IsFiniteMeasure ν]
    {f : unitInterval → unitInterval} {c : ℝ}
    (power : ∀ x, ν.real {y | (P y:ℝ) ∈ Icc x (x+w)} ≤ p)
    (loss : Charge f c) (large : 8*(2:ℝ)^c*ε ≤ w) :
    SmallBall ν (f ∘ P) ε p := by
  intro z
  let S := {y | dist (f (P y):ℝ) z < 2*ε}
  rcases S.eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · change ν.real S ≤ p
    rw [empty,measureReal_empty]
    exact measureReal_nonneg.trans (power 0)
  refine (measureReal_mono ?_).trans (power ((P x:ℝ)-w/2))
  intro y hy
  have d : dist (f (P x)) (f (P y)) ≤ 4*ε := by
    rw [Subtype.dist_eq]
    refine (dist_triangle_right _ _ z).trans ?_
    change dist (f (P x):ℝ) z < 2*ε at hx
    change dist (f (P y):ℝ) z < 2*ε at hy
    linarith only [hx,hy]
  have q := (loss (P x) (P y)).trans (mul_le_mul_of_nonneg_left d (by positivity))
  rw [Subtype.dist_eq,Real.dist_eq,abs_le] at q
  exact ⟨by linarith only [q,large],by linarith only [q,large]⟩

end DistinctPressure.PacketGain.Localization
