import CutOverlaps.HolomorphicTests
import CutOverlaps.CrowdedProducts

/-! The deterministic first-return input is only used when
distinct products crowd together at every fixed exponent.
The real argument uses complex tests but real return counts. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles

variable {A 𝕜 D : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [MeasurableSpace A]
    [Fintype A] {g : A → 𝕜 → 𝕜} {I : Set 𝕜}

def Closing [Nonempty A] (r : Realized g I D) : Prop :=
  Products.Crowding g I → ∃ B c₀ : ℝ, ∃ ℓ : ℕ, 1 ≤ B ∧ 0 < c₀ ∧ 0 < ℓ ∧
    SectionLaw r.system.extension B c₀ ℓ

variable [Nonempty A] [MeasurableSingletonClass A]

theorem closing_bound {p : Process A} {S : ℝ} (r : Realized g I D)
    (reports : ExpReports r.system.inner p S)
    (close : r.Closing)
    (control : ∀ B c₀ : ℝ, ∀ ℓ : ℕ, 1 ≤ B → 0 < c₀ → 0 < ℓ →
      SectionLaw r.system.extension B c₀ ℓ → rateOf r.system.inner p ≤ S) :
    rateOf r.system.inner p ≤ S := by
  by_contra! gap
  obtain ⟨B,c₀,ℓ,base,pos,len,law⟩ := close (Products.crowded r reports gap)
  exact gap.not_ge (control B c₀ ℓ base pos len law)

end CutOverlaps.Components.Realized

namespace CutOverlaps.Lift.Comparison
open Components Geometric Angles

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {I : Set ℝ} {J : Set ℂ} {r : Realized f I Unit} {q : Realized g J Unit}
    {p : Process A} {S θ : ℝ} (h : Comparison r q)

include h

theorem from_tests (hp : p.Positive)
    (good : q.observation.coding.Good p.law θ)
    (tests : Families ℕ p q.observation θ)
    (reports : IntervalReports f I p S) :
    ExpReports r.system.inner p S ∧ (r.Closing → rateOf r.system.inner p ≤ S) := by
  obtain ⟨D,room⟩ := q.system.extension.room
  have lift := (h.toAligned.ordinary p S).mpr reports
  have exp := h.exponential (tests.first.integer (q.observation.distortion room) good lift)
  refine ⟨exp,fun close => r.closing_bound exp close ?_⟩
  obtain ⟨l⟩ := tests 4 (by decide)
  intro B c₀ ℓ base pos len law
  exact rate_from_charts p hp _ r.system.extension h.view good S l.cuts l.k l.events
    l.positive l.measurable l.mass (div_pos l.pos (by norm_num)) exp (h.remote l)
    base pos len law

end CutOverlaps.Lift.Comparison
