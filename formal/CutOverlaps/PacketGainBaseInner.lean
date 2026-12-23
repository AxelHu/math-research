import CutOverlaps.PacketGainBaseReport
import CutOverlaps.PacketGainRowMaps
import Mathlib.Topology.Order.IntermediateValue

/-! The old copy label is formed on its set of actual maps after
the common suffix. No injectivity of the old spellings is assumed.
A fixed point of the common suffix supplies a uniform reading. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect Angles Line

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {p : ℕ → α → ℝ}


open Pressure Phase Components TestGeometry
open scoped Classical Pointwise

variable (o : Source K) (d : LipEnd unitInterval) {m n c a : ℕ}

theorem suffix_fixed : ∃ z : unitInterval, d • z = z := by
  obtain ⟨z,eq⟩ := intermediate_value_univ₂ (a := (0:unitInterval)) (b := (1:unitInterval))
    continuous_subtype_val (continuous_evaluate d) (d • (0:unitInterval) : unitInterval).property.1
    (d • (1:unitInterval) : unitInterval).property.2
  exact ⟨z,Subtype.ext eq.symm⟩

def oldMap (v : Word o.A m) : C(unitInterval,ℝ) where
  toFun x := product o.f v (evaluate d x)
  continuous_toFun := by
    have lip : LipschitzWith 1 (fun z : unitInterval => product o.f v z) := by
      refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      rw [NNReal.coe_one,one_mul]
      exact o.weak m (MobiusOverlaps.Cuts.extend v) x.property y.property
    have inner : Continuous (fun z : unitInterval => d • z) :=
      (continuous_evaluate d).subtype_mk _
    exact lip.continuous.comp inner

abbrev Image (m : ℕ) := Set.range (oldMap o d (m := m))

def intoImage (v : Word o.A m) : Image o d m := ⟨oldMap o d v,v,rfl⟩

theorem image_cap (m : ℕ) :
    (Fintype.card (Image o d m):ℝ) ≤ (Fintype.card o.A:ℝ)^m := by
  have h : Fintype.card (Image o d m) ≤ Fintype.card (Word o.A m) :=
    Fintype.card_range_le (oldMap o d (m := m))
  rw [show Fintype.card (Word o.A m) = (Fintype.card o.A)^m by simp [Word]] at h
  exact_mod_cast h

def oldTag (n c : ℕ) (v : Word o.A m) : Image o d m :=
  coarse ((Fintype.card o.A:ℝ)^m) n c (intoImage o d v)

theorem old_nested (le : c ≤ a) {v w : Word o.A m} (same : oldTag o d n a v = oldTag o d n a w) :
    oldTag o d n c v = oldTag o d n c w :=
  coarse_nested (by positivity : (0:ℝ) < (Fintype.card o.A:ℝ)^m) le same

theorem old_close {v w : Word o.A m} (same : oldTag o d n c v = oldTag o d n c w)
    (z : unitInterval) : dist (product o.f v (evaluate d z))
      (product o.f w (evaluate d z)) ≤ period (c*n) := by
  let f := intoImage o d (m := m)
  have val : dist (f v) (f w) ≤ period (c*n) := coarse_diameter
    (X := Image o d m) (x := f v) (y := f w) (n := n) (c := c)
    (by positivity : (0:ℝ) < (Fintype.card o.A:ℝ)^m) (image_cap o d m) same
  have h : dist (oldMap o d v) (oldMap o d w) ≤ period (c*n) := val
  exact (ContinuousMap.dist_le (f := oldMap o d v) (g := oldMap o d w)
    (period_pos _).le).mp h z

theorem old_reports (size : a*m ≤ c*n) : Reports o a m (oldTag o d n c) := by
  obtain ⟨z,fixed⟩ := suffix_fixed d
  refine ⟨z,z.property,fun x y same => ?_⟩
  have eq : evaluate d z = (z:ℝ) := congrArg Subtype.val fixed
  have h := old_close o d same z
  rw [eq] at h
  exact h.trans (tolerance_anti (Nat.cast_le.mpr size))

end DistinctPressure.PacketGain
