import CutOverlaps.CellProbes
import CutOverlaps.SimultaneousLocalization

/-! Full reference samples. The first cut gives H its original
law, and the screening event does not read H. All cells use a
common flag before a proposal is tested. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase Grid Avoid

variable {A 𝕜 ι K : Type*} [NontriviallyNormedField 𝕜] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {s : Presentation r.inner K} {p : Process A}
    {b N a D R k : ℕ} {B L β θ : ℝ}
    {c : ι → ℕ → ℤ} {S : ι → Set (Path A)}

structure ProbeSample (p : Process A) (r : RegularSystem g I J) (s : Presentation r.inner K)
    (θ : ℝ) (c : ι → ℕ → ℤ) (k : ℕ) (S : ι → Set (Path A)) (b N a D R : ℕ) (L β : ℝ) where
  j : ι
  m : ℕ
  n : ℕ
  long : R*N ≤ m
  short : m ≤ n
  len : b+n ≤ D*N
  first : FirstCut (c j) m (k+1)
  tail : later m (S j)
  observe : ∀ F : Cells (Path A), (words A b).refines F →
    Accurate r.inner b F (period (2*(D*N))) → ∀ M : ℕ,
    ∃ mark, ∃ hm : MeasurableSet mark, ∀ z : Path A,
      Localized r (a+3) N b L (block b m z) →
      Nonempty (Probes r (block b m z) (experiment p b (selected p c (k+1) S j))
        ((words A b).pair (continuation A b m))
        (((continuation A b n).pair (s.coding.cell θ M)).pair (Cells.flag mark hm))
        ((F.pair (continuation A b m)).atPoint z) b N a D M β)

def ProbeSample.sample (t : ProbeSample p r s θ c k S b N a D R L β)
    (positive : 0 < (p.reference (c t.j) (k+1)).real (S t.j))
    (meas : MeasurableSet (S t.j)) (ha : 0 < a)
    (base : 0 ≤ B) (loss : 0 ≤ L) (enough : 1+L*(1+B) ≤ D)
    (n : 1 ≤ N) (small : 1+B ≤ N)
    (bounded : ∀ u v : Path A, 0 < difference r.inner b u v →
      0 < difference r.outer b u v ∧ difference r.outer b u v ≤ (2:ℝ)^B)
    (good : ∀ m : ℕ, R*N ≤ m →
      p.law.real (block 0 m ⁻¹' {H | Localized r (a+3) N b L H})ᶜ ≤ 1/4) :
    Sample p s θ (selected p c (k+1) S) b N a D β where
  j := t.j
  m := t.m
  n := t.n
  short := t.short
  len := t.len
  good := {H | Localized r (a+3) N b L H}
  bad := by
    rw [selected_word t.first positive meas t.tail]
    exact good _ t.long
  observe := by
    intro F word accurate M
    obtain ⟨mark,hm,all⟩ := t.observe F word accurate M
    refine ⟨mark,hm,?_⟩
    intro z loc
    obtain ⟨probe⟩ := all z loc
    exact ⟨probe.tests loc ha base loss enough n small bounded⟩

end CutOverlaps.Geometric
