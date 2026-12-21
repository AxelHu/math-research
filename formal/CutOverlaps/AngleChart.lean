import CutOverlaps.AngleSuccess
import CutOverlaps.LocalizedSampling

/-! A chart now requires compatibility lists and entropy data.
No success or false-alarm probabilities occur in its hypotheses. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped NNReal
namespace CutOverlaps.Geometric
open Components Angles Phase Grid

variable {A 𝕜 K : Type*} [NontriviallyNormedField 𝕜] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {p : Process A} {c : ℕ → ℤ} {S U : Set (Path A)}
    {b N a D M k m l : ℕ} {β θ : ℝ} {H : Word A m}
    {d : Coding A K} {s : Draw p c k S m l β}

structure AngleChart (r : RegularSystem g I J) (s : Draw p c k S m l β)
    (d : Coding A K) (θ : ℝ) (H : Word A m) (U : Set (Path A)) (b N a D M : ℕ) where
  x : I
  factor : ℝ≥0
  lower : 1 ≤ (factor:ℝ)
  upper : (factor:ℝ) ≤ 2^(D*N)
  lists : ∀ j : ℕ, D*N ≤ j → 2*j+D*N ≤ M → ∀ u ∈ U, ∃ e : Children p l β,
    ∀ v ∈ U, permitted a N (difference r.outer b u v) (difference r.inner b u v) →
      tolerance ((j:ℝ)+width A*N) ≤ gap r.inner b (centerAt r H x) factor u v →
      gap r.inner b (centerAt r H x) factor u v ≤ tolerance j →
      s.ListedCells d θ M (block 0 b u) H e (block 0 b v) (tolerance (rare A*N))

def AngleChart.probes (h : AngleChart r s d θ H U b N a D M)
    (fixed : ∀ v ∈ U, block b m v = H) :
    Probes r H (testLaw p c k S b)
      ((words A b).pair (continuation A b m))
      ((Angles.observed d θ b m l M).pair (Cells.flag (s.flag b) (s.flag_measurable b)))
      U b N a D M β := by
  have same (v) (hv : v ∈ U) :
      ((words A b).pair (continuation A b m)).atPoint v = pairWord (block 0 b v) H := by
    rw [←fixed v hv]
    rfl
  refine ⟨h.x,h.factor,h.lower,h.upper,?_⟩
  intro j low high u hu
  obtain ⟨e,cost⟩ := h.lists j low high u hu
  let w := block 0 b u
  refine ⟨s.accept d θ M w H e,s.accept_measurable d θ M w H e,
    s.accept_visible d θ M w H e,?_,?_⟩
  · intro v hv eq
    rw [same v hv,eq]
    exact s.true_success d θ M w H e
  intro v hv allowed lo hi
  rw [same v hv]
  exact s.false_success d θ M w H e _ (tolerance_pos _).le (cost v hv allowed lo hi)

end CutOverlaps.Geometric
