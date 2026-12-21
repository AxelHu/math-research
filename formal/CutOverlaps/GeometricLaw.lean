import CutOverlaps.WindowTrials

/-! One geometric input per desired exponent. Only exponent
four also needs shorter words. The same sample is used for all
small endpoint errors and every admissible choice of endpoint
sets. Exponent zero denotes the unrestricted case. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase

universe uX
variable {X : Type uX} {A I ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype I] [MetricSpace X] [CompactSpace X] {f : A → Action X}
    {p : Process A} {θ : ℝ} {a : ℕ} {s : Presentation f I}

structure Law (ι : Type*) (p : Process A) (s : Presentation f I) (θ : ℝ) (a : ℕ) where
  cuts : ι → ℕ → ℤ
  k : ℕ
  events : ι → Set (Path A)
  δ : ℝ
  measurable : ∀ j, MeasurableSet (events j)
  positive : 0 < δ
  mass : ∀ j, δ ≤ (p.reference (cuts j) k).real (events j)
  D : ℕ
  size : width A ≤ D
  β : ℝ
  pos : 0 < β
  le : β ≤ 1
  tests : ∀ᶠ N : ℕ in atTop, ∀ b ≤ N, b = N ∨ a = 4 →
    Nonempty (Sample p s θ (selected p cuts k events) b N a D β)

theorem small_errors : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ 1/8 :=
  by
    have h : ∀ᶠ η : ℝ in 𝓝 0, η < 1/8 := gt_mem_nhds (by norm_num)
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ lt => lt.le

theorem Law.first (h : Law ι p s θ a) :
    First.Tests.{uX,_,_,_,_} ι p s θ (goal f a) := by
  refine ⟨h.cuts,h.k,h.events,h.δ,h.β/16,h.positive,h.measurable,h.mass,
    div_pos h.pos (by norm_num),?_⟩
  filter_upwards [small_errors] with η small
  intro e
  refine ⟨h.D,h.β,h.pos,?_⟩
  intro B₀
  refine ⟨max B₀ (2*h.D),le_max_left _ _,?_⟩
  filter_upwards [h.tests,eventually_ge_atTop (4*(h.D+1))] with N all large
  obtain ⟨u⟩ := all N le_rfl (Or.inl rfl)
  exact u.first ⟨h.pos,h.le,le_rfl,small,le_rfl,by omega⟩ h.size large (le_max_right _ _)

theorem Law.remote (h : Law ι p s θ 4) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ e : Ends p (selected p h.cuts h.k h.events) (h.β/16) η,
      Phase.Reports.{uX,_,_,_,_} s θ e := by
  filter_upwards [small_errors] with η small
  intro e
  refine ⟨h.D,h.β,h.pos,?_⟩
  filter_upwards [h.tests,eventually_ge_atTop (4*(h.D+1))] with N all large
  intro b size F V word _ acc apart
  obtain ⟨u⟩ := all b size (Or.inr rfl)
  exact u.remote ⟨h.pos,h.le,le_rfl,small,size,by omega⟩ h.size large word acc apart

end CutOverlaps.Geometric
