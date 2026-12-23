import CutOverlaps.LineBernoulli
import CutOverlaps.IndependentPieces

/-! For independent packet records the entire tail observation
is independent of the prefix. This is exact at every length. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Line

variable {A X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [MeasurableSpace X] (ν : Measure A) [IsProbabilityMeasure ν]
    (Y : CutOverlaps.Observation (Path A) X)

theorem separate_tail (future : Y.future) (n : ℕ) (R : Cells X) :
    Separate (independent ν) (words A n) ((Y.moved n).read R) := by
  intro x
  let U := (words A n).atPoint x
  let V := ((Y.moved n).read R).atPoint x
  have pre : splice n ⁻¹' (V ∩ U) = U ×ˢ V := by
    ext z
    have first : block 0 n (splice n z) = block 0 n z.1 := by
      funext i
      have lt : (i.val : ℤ) < n := by exact_mod_cast i.isLt
      simp only [block, Nat.cast_zero, zero_add, splice, if_pos lt]
    have tail : Y.value (shift n (splice n z)) = Y.value (shift n z.2) := by
      apply future
      intro i hi
      simp only [shift, splice, if_neg (show ¬ i + (n : ℤ) < n by omega)]
    change (Y.value (shift n (splice n z)) ∈ R.atPoint (Y.value (shift n x)) ∧
      block 0 n (splice n z) = block 0 n x) ↔ (block 0 n z.1 = block 0 n x ∧
      Y.value (shift n z.2) ∈ R.atPoint (Y.value (shift n x)))
    rw [first, tail, and_comm]
  have mp : MeasurePreserving (splice n) ((independent ν).prod (independent ν))
      (independent ν) := ⟨measurable_splice _,independent_splice ν _⟩
  have meas : MeasurableSet (V ∩ U) :=
    (((Y.moved n).read R).meas x).inter ((words A n).meas x)
  change (independent ν).real (V ∩ U) = (independent ν).real V * (independent ν).real U
  rw [← mp.measureReal_preimage meas.nullMeasurableSet, pre, measureReal_prod_prod, mul_comm]

theorem tail_zero (future : Y.future) (n : ℕ) :
    Y.tailInfo (bernoulli ν) n = 0 := by
  apply sub_eq_zero.mpr
  refine le_antisymm ?_ ((Y.moved n).alone_le _ _)
  apply CutOverlaps.Observation.le_cost
  intro R
  rw [pair_trivial]
  have e := (separate_tail ν Y future n R).zero
  rw [cmi,pair_unit,sub_eq_zero] at e
  have id : trivialCells A = blank _ := by
    apply Cells.ext
    exact fun z => (blank_at z).symm
  rw [entropyOf,id]
  exact e.le

variable [Nonempty A] {f : A → ℝ → ℝ} (r : Components.Realized f segment Unit)

abbrev seen := r.observation.observed r.observation.on_core

theorem prefix_info (n : ℕ) :
    (seen r).pointInfo (bernoulli ν) n = n * r.observation.projectionEntropy (bernoulli ν) := by
  have inj := Phase.Presentation.injective_inner r.system
  have e := r.observation.info_eq r.observation.on_core inj (bernoulli ν) n
  rw [tail_zero ν _ (r.observation.reads_future r.observation.on_core),add_zero] at e
  exact e

theorem first_info :
    (seen r).pointInfo (bernoulli ν) 1 = r.observation.projectionEntropy (bernoulli ν) := by
  simpa using prefix_info ν r 1

end DistinctPressure.PacketGain
