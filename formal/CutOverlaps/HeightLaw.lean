import CutOverlaps.HeightSamples

/-! One fixed finite height rate yields unrestricted point
tests whenever it includes all pairs of products. -/

noncomputable section
open Set Filter MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase

variable {A 𝕜 ι K : Type*} [NontriviallyNormedField 𝕜] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {s : Presentation r.inner K} {p : Process A}
    {a R D₀ : ℕ} {B L θ : ℝ}

def ProbeLaw.unrestricted (h : ProbeLaw ι p r s θ a R D₀ L) (ha : 0 < a)
    (wide : ∀ᶠ N : ℕ in atTop, AllPairs r a N)
    (loc : Localization p r (a+3) R L (1/4))
    (base : 0 ≤ B) (loss : 0 ≤ L) (size : width A ≤ D₀) (enough : 1+L*(1+B) ≤ D₀)
    (bounded : ∀ b, ∀ u v : Path A, 0 < difference r.inner b u v →
      0 < difference r.outer b u v ∧ difference r.outer b u v ≤ (2:ℝ)^B) :
    Law ι p s θ 0 := by
  have high : (D₀:ℝ) ≤ h.D := Nat.cast_le.mpr h.large
  refine ⟨h.cuts,h.k+1,h.events,h.δ,h.measurable,h.positive,h.mass,h.D,size.trans high,
    h.β,h.pos,h.le,?_⟩
  filter_upwards [h.tests,loc,wide,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1+B))]
    with N samples good covers n small
  intro b len kind
  have eq : b = N := kind.resolve_right (by decide)
  subst b
  obtain ⟨t⟩ := samples N le_rfl (Or.inl rfl)
  exact ⟨t.unrestricted covers (h.positive.trans_le (h.mass _)) (h.measurable _) ha
    base loss (enough.trans high) n small (bounded N) (good _ len)⟩

end CutOverlaps.Geometric
