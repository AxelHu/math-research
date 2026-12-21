import CutOverlaps.TaylorPacking
import CutOverlaps.SlopeExperiment
import CutOverlaps.PackedChart

/-! A geometric chart with near and far bounds and one
linear residual. Its cost does not depend on the test scale. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped NNReal
namespace CutOverlaps.Geometric
open Components Angles Phase Grid

variable {A 𝕜 K : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {p : Process A} {c : ℕ → ℤ} {S U : Set (Path A)}
    {b N a D M k m l B L : ℕ} {θ d₁ : ℝ} {H : Word A m}
    {s : Presentation r.inner K} {f : Angles.Readout 𝕜 K} {e : Exponents d₁ (Fintype.card K)}
    {w : SlopeExperiment p s f c k S m l e L B}

structure TaylorChart (w : SlopeExperiment p s f c k S m l e L B)
    (θ : ℝ) (H : Word A m) (U : Set (Path A)) (b N a D M : ℕ) where
  x : I
  factor : ℝ≥0
  lower : 1 ≤ (factor:ℝ)
  upper : (factor:ℝ) ≤ 2^(D*N)
  t : ℝ
  positive : 0 ≤ t
  slope : Fintype.card K * t ≤ e.τ
  room : B*L ≤ D*N
  estimates : ∀ j : ℕ, D*N ≤ j → 2*j+D*N ≤ M → ∀ u ∈ U,
    ∀ v ∈ U, permitted a N (difference r.outer b u v) (difference r.inner b u v) →
      tolerance ((j:ℝ)+width A*N) ≤ gap r.inner b (centerAt r H x) factor u v →
      gap r.inner b (centerAt r H x) factor u v ≤ tolerance j →
      Taylor s w.label θ M (block 0 b u) H (block 0 b v) w.rank j L B t

variable [CompleteSpace 𝕜] [BorelSpace 𝕜]

def TaylorChart.packed (h : TaylorChart w θ H U b N a D M) (pos : 0 < L) :
    PackedChart r (w.draw pos) s.coding θ H U b N a D M := by
  refine ⟨h.x,h.factor,h.lower,h.upper,?_⟩
  intro j lo hi u hu
  let V := (Finset.range (B*L+1)).image (fun n => j-n)
  have levels : V.card ≤ B*L+1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  refine ⟨fun G => j-w.rank G,V,B,perCell K B (h.t*L),?_,
    local_tiles levels h.positive h.slope pos,?_⟩
  · intro G
    exact Finset.mem_image.mpr ⟨w.rank G,Finset.mem_range.mpr (Nat.lt_succ_of_le
      (w.bounds.levels G)),rfl⟩
  intro v hv allowed left right
  exact (h.estimates j lo hi u hu v hv allowed left right).packing w.bounds (h.room.trans lo)

end CutOverlaps.Geometric
