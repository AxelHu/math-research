import CutOverlaps.ClockPacketLight

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Step Phase Decision
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {O P Q : Cells Ω} {β : ℝ} {x y : Ω}

open Dictionary.MetricCode

theorem pay_heavy (O : Cells Ω) (r : Q.refines P) (β : ℝ) :
    reward 1 β * μ.real (light μ O P Q β)ᶜ ≤ cmi μ Q O P := by
  let B := (light μ O P Q β)ᶜ
  have mb : MeasurableSet B := (light_meas μ O r β).compl
  rw [parent_information,←P.mass_sum μ mb,Finset.mul_sum]
  refine Finset.sum_le_sum fun D hD => ?_
  have md := P.part_meas hD
  rw [profit_sum μ md,← Q.mass_sum μ (mb.inter md), Finset.mul_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  by_cases nonempty : (B ∩ D ∩ U).Nonempty
  · obtain ⟨x,⟨bad,d⟩,u⟩ := nonempty
    have a := P.eq_of_mem hD d
    have b := Q.eq_of_mem hU u
    have sub : U ⊆ D := by rw [←a,←b]; exact r x
    have out : U ⊆ B := by
      intro y hy h
      apply bad
      change divergence μ O (Q.atPoint y) (P.atPoint y) < reward 1 β * μ.real (Q.atPoint y) at h
      rw [Q.eq_of_mem hU hy,P.eq_of_mem hD (sub hy),←a,←b] at h
      exact h
    have poor : divergence μ O (Q.atPoint x) (P.atPoint x) ≥ reward 1 β * μ.real (Q.atPoint x) :=
      le_of_not_gt bad
    rw [a,b] at poor
    rw [inter_eq_right.mpr (subset_inter out sub),inter_eq_right.mpr sub]
    exact poor
  rw [show (light μ O P Q β)ᶜ ∩ D ∩ U = ∅ from Set.not_nonempty_iff_eq_empty.mp nonempty,
    measureReal_empty,mul_zero]
  exact divergence_nonneg μ md (md.inter (Q.part_meas hU)) inter_subset_left O

end DistinctPressure.PacketGain.Clock
