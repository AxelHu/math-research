import CutOverlaps.ClosedDiscs
import CutOverlaps.Realization

/-! The enlarged domain of a regular real or complex system is
itself strictly contracted. Avoidance therefore applies to its entire
image, including every boundary point, with the same word length. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Components.RegularSystem
open Avoid

universe v
variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} (r : RegularSystem g I J)

theorem outer_value (n : ℕ) (w : Path A) (x : J) :
    (((multiply r.outer n w).map x):𝕜) = composeMaps g n w x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [multiply,Action.product_apply,ih]
    rfl

theorem outer_shrinks : Shrinking r.outer := by
  intro a x y ne
  exact r.strict a x x.property y y.property (fun eq => ne (Subtype.ext eq))

variable [Nonempty A]

theorem outer_moves (moves : ¬ ∃ x ∈ I, ∀ a, g a x = x) : Moving r.outer := by
  rintro ⟨x,fixed⟩
  have same (a) : g a x = x := congrArg Subtype.val (fixed a)
  let a := Classical.arbitrary A
  have hi : (x:𝕜) ∈ I := (same a) ▸ r.forward a x.property
  exact moves ⟨x,hi,same⟩

variable [CompleteSpace 𝕜] [CompactSpace I] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]

theorem outer_scale (p : Process A) (hp : p.Positive) (live : I.Nonempty)
    (moves : ¬ ∃ x ∈ I, ∀ a, g a x = x)
    {d η : ℝ} (hd : 0 ≤ d) (pos : 0 < η) (small : η ≤ 1) :
    ∃ C R : ℕ, 0 < C ∧ 0 < R ∧ Avoid.Scale.{v} p r.outer d η C R := by
  haveI : CompactSpace J := isCompact_iff_compactSpace.mp r.compact
  obtain ⟨x,hx⟩ := live
  obtain ⟨D,room⟩ := r.extension.room
  exact Avoid.scale.{v} p hp ⟨x,r.sub hx⟩ r.outer_shrinks (r.outer_moves moves)
    (D := D) room.lower hd pos small

end CutOverlaps.Components.RegularSystem
