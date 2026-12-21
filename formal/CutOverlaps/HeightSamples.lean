import CutOverlaps.HeightExtension

/-! At height mode zero only the diagonal length is used.
Every qualifying sample of a fixed positive mode can then
be reused without changing its cuts or its probabilities. -/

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

def ProbeSample.unrestricted (t : ProbeSample p r s θ c k S N N a D R L β)
    (wide : AllPairs r a N) (positive : 0 < (p.reference (c t.j) (k+1)).real (S t.j))
    (meas : MeasurableSet (S t.j)) (ha : 0 < a)
    (base : 0 ≤ B) (loss : 0 ≤ L) (enough : 1+L*(1+B) ≤ D)
    (n : 1 ≤ N) (small : 1+B ≤ N)
    (bounded : ∀ u v : Path A, 0 < difference r.inner N u v →
      0 < difference r.outer N u v ∧ difference r.outer N u v ≤ (2:ℝ)^B)
    (good : ∀ m : ℕ, R*N ≤ m →
      p.law.real (block 0 m ⁻¹' {H | Localized r (a+3) N N L H})ᶜ ≤ 1/4) :
    Sample p s θ (selected p c (k+1) S) N N 0 D β where
  j := t.j
  m := t.m
  n := t.n
  short := t.short
  len := t.len
  good := {H | Localized r (a+3) N N L H}
  bad := by
    rw [selected_word t.first positive meas t.tail]
    exact good _ t.long
  observe := by
    intro F word accurate M
    obtain ⟨mark,hm,all⟩ := t.observe F word accurate M
    refine ⟨mark,hm,?_⟩
    intro z loc
    obtain ⟨probe⟩ := all z loc
    exact ⟨probe.unrestricted wide loc ha base loss enough n small bounded⟩

end CutOverlaps.Geometric
