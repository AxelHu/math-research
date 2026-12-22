import CutOverlaps.PairCosetComplex
import CutOverlaps.PairCosetLine
import CutOverlaps.PairCosetFactor
import CutOverlaps.PairSliceOrdinary

/-! The low-dimensional corollary, including orientation reversal and
degenerate attractors. The same conclusion holds for any group whose
action factors through a finite extension of an abelian subgroup. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {ρ : A → ℝ} {U : A → Module.End ℝ (Space K)}
    {c : A → Space K} (pos : ∀ a, 0 < ρ a) (small : ∀ a, ρ a < 1)
    (iso : ∀ a x, ‖U a x‖ = ‖x‖)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


include iso in
theorem dimension_two_rate (dim : Fintype.card K ≤ 2) : rateOf U p = 0 := by
  by_cases two : Fintype.card K = 2
  · let e : Space K ≃ₗᵢ[ℝ] ℂ :=
      (Complex.orthonormalBasisOneI.reindex (Fintype.equivFinOfCardEq two).symm).repr.symm
    exact (PlaneRotation.steps e U iso).zero p
  have one : finrank ℝ (Space K) ≤ 1 := by
    rw [finrank_euclideanSpace]
    omega
  exact (lineSteps U one).zero p

theorem dimension_two (hp : p.Positive) (dim : Fintype.card K ≤ 2) (b : A → Space K) :
    let s := RatioMark.maps ρ U pos small iso
    Report s b p ∧ fibres s b p ∧ ordinary s b p :=
  zero_rotation pos small iso p hp (dimension_two_rate iso p dim) b

theorem commuting (hp : p.Positive) {F Z : Type*} [Fintype F] [CommMonoid Z]
    (q : CommutingSteps U F Z) (b : A → Space K) :
    let s := RatioMark.maps ρ U pos small iso
    Report s b p ∧ fibres s b p ∧ ordinary s b p :=
  zero_rotation pos small iso p hp (q.zero p) b


theorem virtually_abelian (hp : p.Positive) {G : Type*} [Group G] (H : Subgroup G)
    [H.Normal] [IsMulCommutative H] [Finite (G ⧸ H)] (f : A → G)
    (π : G →* Module.End ℝ (Space K)) (same : ∀ a, π (f a) = U a) (b : A → Space K) :
    let s := RatioMark.maps ρ U pos small iso
    Report s b p ∧ fibres s b p ∧ ordinary s b p := by
  letI := Fintype.ofFinite (G ⧸ H)
  let q := quotientSteps H f
  let t : CommutingSteps U (G ⧸ H) H := {
    start := q.start
    step := q.step
    emit := q.emit
    eval z i := π (q.eval z i)
    init := by rw [q.init,map_one]
    update := by
      intro z i a
      rw [←same a,←map_mul,q.update]
  }
  exact commuting pos small iso p hp t b

end CutOverlaps.Dictionary.MetricCode
