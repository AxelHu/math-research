import CutOverlaps.MetricCriterion

/-! Detection on the original domain. A common fixed point of
the enlarged system must be the coding point of every path,
hence belongs to the original domain. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Phase.Presentation

variable {A 𝕜 D : Type*} [RCLike 𝕜] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {I : Set 𝕜} (r : Realized g I D)

omit [MeasurableSingletonClass A] in
theorem moving_iff : Avoid.Moving r.system.inner ↔ ¬ ∃ x ∈ I, ∀ i, g i x = x := by
  constructor
  · rintro move ⟨x,inI,fixed⟩
    exact move ⟨⟨x,r.contains inI⟩,fun i => Subtype.ext (fixed i)⟩
  · rintro move ⟨z,fixed⟩
    let w := Classical.arbitrary (Path A)
    have inside := r.coded w
    rw [r.observation.pinned r.system.shrinking fixed] at inside
    exact move ⟨z,inside,fun i => congrArg Subtype.val (fixed i)⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (p : Process A)

theorem entropy_iff (hp : p.Positive) :
    0 < r.observation.projectionEntropy p ↔ ¬ ∃ x ∈ I, ∀ i, g i x = x :=
  (r.observation.projection_pos_iff r.observation.on_core p hp r.system.shrinking
    (injective_inner r.system)).trans r.moving_iff

theorem diffuse_iff (hp : p.Positive) :
    NoAtoms (r.observation.imageLaw p) ↔ ¬ ∃ x ∈ I, ∀ i, g i x = x :=
  (r.observation.no_atoms_iff p hp r.system.shrinking (injective_inner r.system)
    Subtype.val Subtype.val_injective (measurable_subtype_coe.comp r.observation.on_core)).trans
    r.moving_iff

end CutOverlaps.Components.Realized
