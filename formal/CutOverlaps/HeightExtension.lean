import CutOverlaps.DifferenceRealTargets

/-! A bound on logarithmic growth, with no lower bound on
individual distances. In this regime the same derivative
test handles all nonzero contrasts at once. -/

noncomputable section
open Set Filter MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜] [Nonempty A]
    [MeasurableSpace A] [Fintype A] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    [CompactSpace I] [CompactSpace J] {r : RegularSystem g I J}
    {m N a D M : ℕ} {B L β : ℝ} {H : Word A m}
    {Q : Measure (Path A)} {P O : Cells (Path A)} {U : Set (Path A)}

def AllPairs (r : RegularSystem g I J) (a N : ℕ) : Prop :=
  ∀ u v : Path A, 0 < difference r.inner N u v →
    height (difference r.outer N u v) (difference r.inner N u v) ≤ magnitude ((a+3)*N)

def HeightGrowth (r : RegularSystem g I J) : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∀ᶠ N : ℕ in atTop, AllPairs r a N

def Probes.unrestricted (s : Probes r H Q P O U N N a D M β)
    (wide : AllPairs r a N) (loc : Localized r (a+3) N N L H) (ha : 0 < a)
    (base : 0 ≤ B) (loss : 0 ≤ L) (enough : 1+L*(1+B) ≤ D)
    (n : 1 ≤ N) (small : 1+B ≤ N)
    (bounded : ∀ u v : Path A, 0 < difference r.inner N u v →
      0 < difference r.outer N u v ∧ difference r.outer N u v ≤ (2:ℝ)^B) :
    ProductTests r.inner Q P O U N N 0 D M β := by
  refine ProductTests.of_height (centerAt r H s.x) s.factor s.lower s.upper
    base loss enough n small (difference r.outer N) (fun u _ v _ => bounded u v) ?_ ?_
  · intro u _ v _ perm
    exact loc.evaluation ha s.x u v ⟨perm.1,Or.inr (wide u v perm.1)⟩
  intro k lo hi u hu
  obtain ⟨E,me,read,yes,no⟩ := s.probe k lo hi u hu
  exact ⟨E,me,read,yes,fun v hv perm =>
    no v hv ⟨perm.1,Or.inr (wide u v perm.1)⟩⟩

end CutOverlaps.Geometric
