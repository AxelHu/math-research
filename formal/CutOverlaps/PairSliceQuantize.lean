import CutOverlaps.PairSliceKernel
import Mathlib.MeasureTheory.Function.Floor

/-! Quantize all conditional cell probabilities jointly, retaining
any other prescribed finite reading of the conditioning value. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.Slice
open Cells

variable {Ω Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Z}
    (mY : Measurable Y)

theorem difference {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ)
    (same : ⌊a * (n+1)⌋₊ = ⌊b * (n+1)⌋₊) : |a-b| ≤ 1 / (n+1) := by
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  have aux : |(a-b)*((n:ℝ)+1)| ≤ 1 := by
    rw [abs_le]
    have low := Nat.floor_le (show 0 ≤ a*((n:ℝ)+1) by positivity)
    have high := Nat.lt_floor_add_one (a*((n:ℝ)+1))
    rw [same] at low high
    have l := Nat.floor_le (show 0 ≤ b*((n:ℝ)+1) by positivity)
    have h := Nat.lt_floor_add_one (b*((n:ℝ)+1))
    constructor <;> linarith only [low,high,l,h]
  rwa [abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1)] at aux

theorem quantum (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Z)
    (G : Cells Ω) (R : Cells Z) (n : ℕ) :
    ∃ S : Cells Z, S.refines R ∧
      ∀ z w, w ∈ S.atPoint z → ∀ x,
        |(posterior μ Y w).real (G.atPoint x) - (posterior μ Y z).real (G.atPoint x)| ≤
          1 / (n+1) := by
  let tick := fun z (U : ↥G.parts) => ⌊(posterior μ Y z).real U.val * (n+1)⌋₊
  have meas : Measurable tick := by
    refine measurable_pi_lambda _ fun U => ?_
    exact (((Kernel.measurable_coe _ (G.part_meas U.property)).ennreal_toReal).mul_const _).nat_floor
  have finite : (range tick).Finite := by
    have high : {v : ↥G.parts → ℕ | ∀ U, v U ∈ Iic (n+1)}.Finite :=
      Set.Finite.pi' (t := fun _ : ↥G.parts => Iic (n+1)) (fun _ => finite_Iic _)
    apply high.subset
    rintro _ ⟨z,rfl⟩ U
    change ⌊(posterior μ Y z).real U.val * ((n:ℝ)+1)⌋₊ ≤ n+1
    have bound : (posterior μ Y z).real U.val ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    exact Nat.floor_le_of_le (by
      push_cast
      exact mul_le_of_le_one_left (by positivity) bound)
  let T := Cells.byLabel tick (fun t => meas (measurableSet_singleton t)) finite
  refine ⟨R.pair T,R.fst T,?_⟩
  intro z w h x
  have e : tick w = tick z := h.2
  exact difference measureReal_nonneg measureReal_nonneg n
    (congrFun e ⟨_,G.finite.mem_toFinset.mpr (mem_range_self x)⟩)


end CutOverlaps.Slice
