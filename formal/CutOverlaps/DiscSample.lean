import CutOverlaps.DiscSampling
import CutOverlaps.RealizedRate

/-! A direct constructor for both the ordinary and the remote tests.
The sampler need not supply a probability estimate for its H words. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps
open Components Avoid

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {m : ℕ}

theorem Components.RegularSystem.safe_iff (r : RegularSystem g I J)
    {T : Type*} (centers : T → 𝕜) (ρ : ℝ) (w : Path A) :
    block 0 m w ∈ Avoid.safe r.outer Subtype.val m ρ centers ↔
      ∀ i, ∀ z ∈ J, 2*ρ < dist (composeMaps g m w z) (centers i) := by
  change (∀ i x, 2*ρ <
    dist (((point r.outer m (block 0 m w)).map x):𝕜) (centers i)) ↔ _
  rw [point_eq]
  constructor
  · intro h i z hz
    rw [←r.outer_value m w ⟨z,hz⟩]
    exact h i _
  intro h i z
  rw [r.outer_value]
  exact h i z z.property

namespace Geometric
open Phase Grid

universe v
variable {X U Y ι K : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace U]
    [MetricSpace Y] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype K] {f : A → Action X} {s : Presentation f K}
    {p : Process A} {c : ι → ℕ → ℤ} {R : ι → Set (Path A)} {k : ℕ}
    {b n a D C L N : ℕ} {d θ β : ℝ} {T : Type v} [Fintype T]
    {outer : A → Action U} {incl : U → Y}

def Sample.of_discs (h : Avoid.Scale.{v} p outer d (1/4) C L)
    (j : ι) (cuts : FirstCut (c j) m (k+1))
    (mass : 0 < (p.reference (c j) (k+1)).real (R j))
    (hR : MeasurableSet (R j)) (tail : later m (R j))
    (hn : 0 < N) (size : (Fintype.card T:ℝ) ≤ d^N)
    (iso : Isometry incl) (centers : T → Y) (long : L*N ≤ m)
    (short : m ≤ n) (len : b+n ≤ D*N)
    (observe : ∀ F : Cells (Path A), (words A b).refines F →
      Accurate f b F (period (2*(D*N))) → ∀ M : ℕ,
      ∃ mark, ∃ hm : MeasurableSet mark, ∀ z : Path A,
        block b m z ∈ Avoid.safe outer incl m (tolerance ((C*N:ℕ):ℝ)) centers →
        Nonempty (ProductTests f (experiment p b (selected p c (k+1) R j))
          ((words A b).pair (continuation A b m))
          (((continuation A b n).pair (s.coding.cell θ M)).pair (Cells.flag mark hm))
          ((F.pair (continuation A b m)).atPoint z) b N a D M β)) :
    Sample p s θ (selected p c (k+1) R) b N a D β where
  j := j
  m := m
  n := n
  short := short
  len := len
  good := Avoid.safe outer incl m (tolerance ((C*N:ℕ):ℝ)) centers
  bad := h.selected cuts mass hR tail b hn size iso centers long
  observe := observe

end Geometric
end CutOverlaps
