import CutOverlaps.HistoryShift
import CutOverlaps.SecantPrice

/-! Dyadic prices change by a bounded amount under a map with
controlled expansion. The bound is independent of the shift. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Shift
open Cells Phase
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {N J F c m n u v : ℕ} {δ ε : ℝ}
    {X Y W : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (τ : Measure W) [IsProbabilityMeasure τ]

abbrev fee (c : ℕ) := GroupGain.loss (2*2^c+1)

theorem compare (f g : W → ℝ)
    (near : ∀ x y, dist (g x) (g y) ≤ period n →
      dist (f x) (f y) ≤ (2:ℝ)^c*period m) :
    GroupGain.H τ m f ≤ GroupGain.H τ n g + fee c := by
  let U := Dictionary.label (fun w => GroupGain.bin n (g w))
  have h : ∀ x y, y ∈ U.atPoint x → |f y-f x| ≤ ((2^c:ℕ):ℝ)*period m := by
    intro x y same
    have eq : digit n 0 (g y) = digit n 0 (g x) := by
      simpa only [digit,add_zero] using (show GroupGain.bin n (g y) =
        GroupGain.bin n (g x) from same)
    rw [←Real.dist_eq,Nat.cast_pow,Nat.cast_ofNat]
    exact near y x ((Real.dist_eq _ _).le.trans (Phase.close eq))
  have e := (GroupGain.local_list f U h).price τ (by omega) MeasurableSet.univ
  rw [probReal_univ,one_mul] at e
  exact (Tail.expense _ U).trans (add_le_add le_rfl e)

theorem observed (f : W → unitInterval) (m : ℕ) :
    Tail.level (τ.map f) m = GroupGain.H τ m (fun w => (f w).val) := by
  have h := Profile.on_code τ f m
  have e : Profile.code f m = fun w => GroupGain.bin m (f w).val := by
    funext w
    simp only [Profile.code,digit,add_zero,GroupGain.bin]
  rw [e] at h
  exact h

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem shifted (f : W → unitInterval) (g : X × Fin J → unitInterval → ℝ)
    (bound : Controlled g c) (x : X) (j : Fin J) (le : j.val ≤ m) :
    |GroupGain.H τ m (g (x,j) ∘ f) - Tail.level (τ.map f) (m-j.val)| ≤ fee c := by
  rw [observed]
  have e : period m = period j.val*period (m-j.val) := by
    rw [← Angles.period_add,Nat.add_sub_of_le le]
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add'.mpr
    apply compare
    intro z w same
    refine (bound x j (f z) (f w)).2.trans ?_
    rw [e,←mul_assoc]
    exact mul_le_mul_of_nonneg_left same (by have := period_pos j.val; positivity)
  apply sub_le_iff_le_add'.mpr
  apply compare
  intro z w same
  apply le_of_mul_le_mul_left _ (period_pos (j.val+c))
  refine (bound x j (f z) (f w)).1.trans (same.trans_eq ?_)
  rw [e,Angles.period_add,mul_assoc,←mul_assoc (period c),mul_comm (period c),
    TestGeometry.cancel_period,one_mul]

end CutOverlaps.History.Shift
