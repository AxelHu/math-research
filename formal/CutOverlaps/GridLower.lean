import CutOverlaps.DecodeReading
import CutOverlaps.ChunkReading
import CutOverlaps.LowerArithmetic

/-! Recover a fixed finite point reading at every block start.
The exterior-information loss per block vanishes as the fixed
block size increases. No exact dimensionality theorem is needed. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

include d live sub in
theorem chunk_increment {a : ℝ} (above : s.lyapunov p < a) (m : ℕ) :
    ∃ C : ℝ, ∀ n L : ℕ, n*a+C ≤ L →
      Chunk.gain p (s.coding.cell 0 L) n +
        (m*s.projectionEntropy p - exteriorInfo p m - 3) ≤
      Chunk.gain p (s.coding.cell 0 L) (n+m) := by
  obtain ⟨R,near⟩ := s.witness s.on_core (injective_inner r) p m
  obtain ⟨C,all⟩ := s.decode_reading d live sub p above R
  refine ⟨C,?_⟩
  intro n L le
  have step := Chunk.increment p (s.coding.cell 0 L) ((s.observed s.on_core).read R)
    n m (all n L le)
  unfold projectionEntropy
  linarith only [step,near]

include d live sub in
theorem grid_lower {t : ℝ} (target : t < s.ratio p) :
    ∀ᶠ L : ℕ in atTop, t*L ≤ entropyOf p (s.coding.cell 0 L) := by
  by_cases ht : t < 0
  · exact Eventually.of_forall fun L =>
      (mul_nonpos_of_nonpos_of_nonneg ht.le (Nat.cast_nonneg _)).trans
        (entropy_nonneg p.law MeasurableSet.univ _ _)
  have pos := s.lyapunov_positive d live sub p
  obtain ⟨a,c,above,first,last⟩ := ProfileArithmetic.slopes pos
    (show t < s.projectionEntropy p / s.lyapunov p from target)
  have large := pos.trans above
  obtain ⟨m,hm,price⟩ := ProfileArithmetic.chunk_size p last
  obtain ⟨C,all⟩ := s.chunk_increment d live sub p above m
  filter_upwards [ProfileArithmetic.chunks large (not_lt.mp ht) first hm C] with L ready
  obtain ⟨k,pay,bound⟩ := ready
  refine bound.trans (Chunk.total p _ m k hm _ ?_)
  intro n hn
  have room := (add_le_add (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hn.le) large.le) le_rfl).trans pay
  exact (add_le_add le_rfl price).trans (all n L room)

end CutOverlaps.Phase.Presentation
