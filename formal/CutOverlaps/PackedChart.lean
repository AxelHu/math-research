import CutOverlaps.AngleChart
import CutOverlaps.PolynomialScreen
import CutOverlaps.CompatibilityPacking

/-! The spatial scale may depend on G, the proposed word, the
chart and the test scale. It is fixed before the alternative v.
There is no compatibility assumption involving heavy children. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped NNReal
namespace CutOverlaps.Geometric
open Components Angles Phase Grid

variable {A 𝕜 K : Type*} [NontriviallyNormedField 𝕜] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {p : Process A} {c : ℕ → ℤ} {S U : Set (Path A)}
    {b N a D M k m l z L : ℕ} {θ d₀ d₁ C : ℝ} {H : Word A m}
    {d : Coding A K} {e : Exponents d₁ d₀} {s : DerivativeDraw p c k S m l e C z L}

structure PackedChart (r : RegularSystem g I J) (s : DerivativeDraw p c k S m l e C z L)
    (d : Coding A K) (θ : ℝ) (H : Word A m) (U : Set (Path A)) (b N a D M : ℕ) where
  x : I
  factor : ℝ≥0
  lower : 1 ≤ (factor:ℝ)
  upper : (factor:ℝ) ≤ 2^(D*N)
  packing : ∀ j : ℕ, D*N ≤ j → 2*j+D*N ≤ M → ∀ u ∈ U,
    ∃ (level : Word A l → ℕ) (V : Finset ℕ) (B Q : ℕ), (∀ G, level G ∈ V) ∧
      V.card * (boxes K B * (Q:ℝ)) * tolerance (e.τ*L) ≤ C * (L:ℝ)^z ∧
      ∀ v ∈ U, permitted a N (difference r.outer b u v) (difference r.inner b u v) →
        tolerance ((j:ℝ)+width A*N) ≤ gap r.inner b (centerAt r H x) factor u v →
        gap r.inner b (centerAt r H x) factor u v ≤ tolerance j →
        Packing s.label s.angle d θ M (block 0 b u) H (block 0 b v) level L B Q

def PackedChart.chart (h : PackedChart r s d θ H U b N a D M)
    (meas : MeasurableSet S) (mass : 0 < (p.reference c (k+1)).real S)
    (budget : Budget e (rare A) C z L N) (profile : Profile p d L (e.d*L) e.β) :
    AngleChart r (s.draw meas mass budget) d θ H U b N a D M := by
  refine ⟨h.x,h.factor,h.lower,h.upper,?_⟩
  intro j lo hi u hu
  obtain ⟨level,V,B,Q,levels,cost,geometry⟩ := h.packing j lo hi u hu
  have pos : 0 < e.d*L := mul_pos e.dpos (Nat.cast_pos.mpr budget.positive)
  refine ⟨profile.children pos level,?_⟩
  intro v hv allowed lower upper
  exact Packing.lists (s := s.draw meas mass budget) (geometry v hv allowed lower upper)
    profile pos V levels (budget.pay _ cost)

end CutOverlaps.Geometric
