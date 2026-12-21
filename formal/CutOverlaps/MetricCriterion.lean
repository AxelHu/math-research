import CutOverlaps.MetricCoding
import CutOverlaps.AtomCriterion

/-! Intrinsic version, with no presentation or prescribed
coordinates among the inputs. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Shrinking

variable {A X : Type*} [MetricSpace X] [CompactSpace X] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace X] [BorelSpace X]
    {f : A → Action X} (h : Shrinking f) (x₀ : X) (p : Process A)

theorem classification (hp : p.Positive) (inj : ∀ i, Function.Injective (f i).map) :
    let Y := h.observation x₀
    (NoAtoms (p.law.map (h.limitPoint x₀)) ↔ Avoid.Moving f) ∧
    (0 < Y.projection p ↔ Avoid.Moving f) ∧
    0 ≤ Y.projection p ∧ Y.projection p ≤ rateOf f p ∧
    Tendsto (fun n => Y.pointInfo p n / n) atTop (𝓝 (Y.projection p)) ∧
    (Avoid.Moving f → ∃ a : ℕ, 0 < a ∧ ∃ c : ℝ, 0 < c ∧ ∀ b : ℕ,
      Y.pointInfo p b + c ≤ Y.pointInfo p (b+a)) := by
  let s := h.metric x₀
  have m : Measurable s.point := h.point_measurable x₀
  exact ⟨s.no_atoms_iff p hp h inj id Function.injective_id m,
    h.criterion x₀ p hp inj,s.projection_nonneg m inj p,s.projection_rate m inj p,
    s.info_limit m inj p,s.uniform_increase m inj p hp h⟩

end CutOverlaps.Components.Shrinking
