import CutOverlaps.PairMetricReport
import CutOverlaps.PairMetricZero

/-! Original similarity data and a concrete quotient-rate minimum.
The orthogonal-entropy condition only enters zero_formula. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {ρ : A → ℝ} {U : A → Module.End ℝ (Space K)}
    {c : A → Space K} (pos : ∀ a, 0 < ρ a) (small : ∀ a, ρ a < 1)
    (iso : ∀ a x, ‖U a x‖ = ‖x‖)

theorem action_eq (i : A) (x : Space K) :
    (RatioMark.maps ρ U pos small iso i).unitaryPart x = U i x := by
  change (ρ i)⁻¹ • ρ i • U i x = U i x
  exact inv_smul_smul₀ (pos i).ne' _

theorem inv_iff (V : Plane K) :
    invariant (RatioMark.maps ρ U pos small iso) V ↔ ∀ i, V.map (U i) = V := by
  let s := RatioMark.maps ρ U pos small iso
  constructor
  · intro h i
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [←action_eq pos small iso]
      exact h i x hx
    intro x hx
    refine ⟨_,reverse_inclusion V (s i).unitaryPart (h i) x hx,?_⟩
    rw [←action_eq pos small iso]
    exact (s i).unitaryPart.apply_symm_apply x
  intro h i x hx
  rw [action_eq,←h i]
  exact ⟨x,hx,rfl⟩

theorem on_cosets {V : Plane K} (inv : ∀ i, V.map (U i) = V) (i : A) (x : Space K) :
    induced (RatioMark.maps ρ U pos small iso) c V i (V.mkQ x) =
      V.mkQ (c i + ρ i • U i x) :=
  induced_step ((inv_iff pos small iso V).mpr inv) i x

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem arbitrary_formula (hp : p.Positive) (b : A → Space K) :
    let s := RatioMark.maps ρ U pos small iso
    Report s b p ∧ (ordinary s b p ↔ strictEndpoint s b p) :=
  ⟨report p hp small,ordinary_criterion p hp small⟩

theorem zero_formula (hp : p.Positive) (zero : rateOf U p = 0) (b : A → Space K) :
    let s := RatioMark.maps ρ U pos small iso
    Report s b p ∧ ordinary s b p := by
  let s := RatioMark.maps ρ U pos small iso
  let r := ClockRange.make s small
  obtain ⟨B,c,pB,norm,eq⟩ := rescale (s := s) b small
  exact ⟨report p hp small,(ordinary_iff r norm p pB eq).mpr
    (zero_minimum pos small iso p hp zero norm)⟩


end CutOverlaps.Dictionary.MetricCode
