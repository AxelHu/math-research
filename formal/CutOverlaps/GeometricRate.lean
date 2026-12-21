import CutOverlaps.GeometricLaw

/-! For the full comparison, exponent four supplies both
a first refinement and the remote tests. For the exact-label
route a single unrestricted family suffices. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps
open Components
namespace Geometric

universe uX
variable {X : Type uX} {A I ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype I] [MetricSpace X] [CompactSpace X] {f : A → Action X}
    {p : Process A} {θ : ℝ} {s : Phase.Presentation f I}

def Families (ι : Type*) (p : Process A) (s : Phase.Presentation f I) (θ : ℝ) : Prop :=
  ∀ a : ℕ, 0 < a → Nonempty (Law ι p s θ a)

theorem Families.first (h : Families ι p s θ) : First.AllTargets.{uX,_,_,_,_} ι p s θ := by
  intro a pos
  obtain ⟨l⟩ := h a pos
  have eq : goal f a = First.target f a := by funext n; simp [goal,pos.ne']
  rw [←eq]
  exact l.first

theorem Law.exact_tests (h : Law ι p s θ 0) :
    First.Tests.{uX,_,_,_,_} ι p s θ (productLabel f) := by
  have eq : goal f 0 = productLabel f := by funext n; simp [goal]
  rw [←eq]
  exact h.first

end Geometric

variable {A X Y I : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype I]

theorem rate_from_products (ι : Type*) (p : Process A) (hp : p.Positive)
    (f : A → Action X) (g : Extension f Y) (s : Phase.Presentation f I) :
    ∃ θ : ℝ, s.coding.Good p.law θ ∧ ∀ S : ℝ, OrdinaryReports f p S →
      (Geometric.Law ι p s θ 0 → rateOf f p ≤ S) ∧
      (Geometric.Families ι p s θ → ExpReports f p S ∧
        ∀ (B c₀ : ℝ) (ℓ : ℕ), 1 ≤ B → 0 < c₀ → 0 < ℓ →
          SectionLaw g B c₀ ℓ → rateOf f p ≤ S) := by
  obtain ⟨θ,good,comparison⟩ := rate_from_ordinary ι ι p hp f g s
  refine ⟨θ,good,?_⟩
  intro S reports
  obtain ⟨exactCase,general⟩ := comparison S reports
  refine ⟨fun h => exactCase h.exact_tests,?_⟩
  intro tests
  obtain ⟨exp,step⟩ := general tests.first
  obtain ⟨l⟩ := tests 4 (by decide)
  exact ⟨exp,fun B c₀ ℓ => step l.cuts l.k l.events l.δ (l.β/16) B c₀ ℓ
    l.positive l.measurable l.mass (div_pos l.pos (by norm_num)) l.remote⟩

end CutOverlaps
