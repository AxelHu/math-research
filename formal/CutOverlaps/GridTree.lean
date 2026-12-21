import CutOverlaps.GridAnalysis
import CutOverlaps.TreeReports

/-! An experiment may use a larger probability space, for
example the product of the path space and a random grid shift.
The tree estimate itself is derived, not supplied. -/

noncomputable section
open MeasureTheory Filter Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Components

universe uΩ
variable {A M ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Monoid M] [MetricSpace M]

structure Certificate (p : Process A) (ρ : Measure (Path A))
    (b : ℕ) (F V : Cells (Path A)) (K d : ℝ) (N : ℕ) where
  Ω : Type uΩ
  [space : MeasurableSpace Ω]
  actual : Measure Ω
  reference : Measure Ω
  sample : Measure Ω
  [probActual : IsProbabilityMeasure actual]
  [probReference : IsProbabilityMeasure reference]
  [probSample : IsProbabilityMeasure sample]
  path : Ω → Path A
  law : MeasurePreserving path actual p.law
  retained : ∀ x, ρ.real ((words A b).atPoint x) ≤
    K * (sample.map path).real ((words A b).atPoint x)
  analysis : Analysis actual reference sample ((words A b).read law.measurable)
    (F.read law.measurable) (V.read law.measurable) K d N

attribute [instance] Certificate.space Certificate.probActual Certificate.probReference
  Certificate.probSample

variable {p : Process A} {ν : ι → Measure (Future A)} {ε η : ℝ} {e : Ends p ν ε η}
    {ρ : Measure (Path A)} {F V : Cells (Path A)} {K d : ℝ} {N b : ℕ} {f : A → M}

omit [MetricSpace M] in
theorem Certificate.charge [IsFiniteMeasure ρ]
    (a : Certificate p ρ b F V K d N) (hk : 0 ≤ K) (hd : 0 ≤ d)
    (word : (words A b).refines F) (product : (productLabel f b).refines V) :
    Cells.entropy ρ univ V F ≤ constant K * (1 + (N:ℝ)*d) := by
  have full : (words A b).refines (productLabel f b) :=
    fun _ _ h => (product_eq f b _ _).mpr (multiply_depends f b h)
  exact projected_bound a.law.measurable a.analysis word (full.trans product) hk hd a.retained

def drop (u : Profile) (N : ℕ) := u.e ((2:ℕ)^N / 8) - u.e (((2:ℕ)^N)^7)

theorem drop_nonneg (u : Profile) (N : ℕ) : 0 ≤ drop u N := by
  apply sub_nonneg.mpr
  exact u.decreasing ((Nat.div_le_self _ _).trans
    (le_self_pow₀ (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) (by decide)))

def TestsAt (f : A → M) (e : Ends p ν ε η) (u : Profile) (N : ℕ) : Prop :=
  ∀ b ≤ N, ∀ F V : Cells (Path A), (words A b).refines F →
    (productLabel f b).refines V →
    Accurate f b F (tolerance (magnitude N / 2)) →
    Apart f b V (tolerance (magnitude N ^ 4)) →
    ∃ j, Nonempty (Certificate.{uΩ,_} p
      (ProbabilityTheory.cond p.law (e.rejected j b N)ᶜ) b F V u.C (drop u N) N)

def TestReports (f : A → M) (e : Ends p ν ε η) : Prop :=
  ∃ u, ∀ᶠ N in atTop, TestsAt.{uΩ,_,_,_} f e u N

theorem TestReports.tree (h : TestReports f e) : TreeReports f e := by
  obtain ⟨u,all⟩ := h
  refine ⟨{ u with C := constant u.C, cost := constant_nonneg u.cost },?_⟩
  filter_upwards [all] with N hn
  intro b hb F V word product acc apart
  obtain ⟨j,⟨a⟩⟩ := hn b hb F V word product acc apart
  exact ⟨j,a.charge u.cost (drop_nonneg u N) word product⟩

end CutOverlaps.Grid
