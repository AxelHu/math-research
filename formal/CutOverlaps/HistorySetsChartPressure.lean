import CutOverlaps.HistorySetsChartSlope

/-! Biholomorphic changes preserve every nonnegative value of the
distinct-map pressure. Even the finite level sums have bounded ratios. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}



variable {U : Set ℂ} {g : A → ℂ → ℂ} {h k : ℂ → ℂ} {s D : ℝ}
    {F : OpenFamily Ω f} {G : OpenFamily U g}

namespace Change
variable (C : Change F G h k)
include C

variable [Fintype A]

theorem sums (c : Core F K) (hs : 0 ≤ s) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, Z (h '' K) G s n ≤ B * Z K F s n := by
  obtain ⟨B,hB,le⟩ := C.scales c
  refine ⟨B^s,Real.rpow_pos_of_pos hB s,fun n => ?_⟩
  unfold Z part
  rw [C.level_eq n,Finset.sum_image C.injective.injOn,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  exact (Real.rpow_le_rpow (scale_nonneg _ _) (le n a ha) hs).trans_eq
    (Real.mul_rpow hB.le (c.pos ha).le)

variable [Nonempty A]

theorem pressure_le (c : Core F K) (hs : 0 ≤ s) : pressure (h '' K) G s ≤ pressure K F s := by
  obtain ⟨B,hB,le⟩ := C.sums c hs
  have small : Tendsto (fun n : ℕ => DistinctPressure.Pressure.bits B / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := small.add (c.limit hs)
  rw [zero_add] at lim
  refine le_of_tendsto_of_tendsto' ((C.image c).limit hs) lim fun n => ?_
  simp only [←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact (bits_le ((C.image c).Z_pos s n) (le n)).trans_eq (bits_mul hB (c.Z_pos s n))

theorem pressure_eq (c : Core F K) (hs : 0 ≤ s) : pressure (h '' K) G s = pressure K F s := by
  refine le_antisymm (C.pressure_le c hs) ?_
  simpa only [C.undo c] using C.reverse.pressure_le (C.image c) hs

theorem at_base (ho : o ∈ Ω) : h '' attractor f o = attractor g (h o) :=
  (C.image (core F ho)).unique (C.forward ho)

end Change

end CutOverlaps.History.Sets
