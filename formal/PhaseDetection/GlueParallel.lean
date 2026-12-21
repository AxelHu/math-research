import PhaseDetection.GlueRows
import PhaseDetection.GlueProbe
import Mathlib.Data.Fintype.Sum

/-!
# Disjoint sums and equality constraints for readout tests

Two tests can be run on disjoint sets of rows. The first permutations
of auxiliary rows are always the identity. We use a single concrete
matched table to impose all the needed column equalities simultaneously.
This may impose additional equalities, but the witness and all of its
scalar multiples always remain solutions.
-/

namespace PhaseDetection.Glue

open Refinement

variable {F V J I H : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F}

/-- A block sum of column permutations. -/
def parallel (π : J → Equiv.Perm I) (σ : J → Equiv.Perm H) :
    J → Equiv.Perm (I ⊕ H) := fun j => Equiv.sumCongr (π j) (σ j)

theorem parallel_match {π τ : J → Equiv.Perm I} {σ υ : J → Equiv.Perm H}
    {X Y : I → V} {U W : H → V} (left : Match L π τ X Y) (right : Match L σ υ U W) :
    Match L (parallel π σ) (parallel τ υ) (Sum.elim X U) (Sum.elim Y W) := by
  rintro j (i | h)
  · exact left j i
  · exact right j h

theorem restrict_left {π τ : J → Equiv.Perm I} {σ υ : J → Equiv.Perm H}
    {X Y : I ⊕ H → V} (hm : Match L (parallel π σ) (parallel τ υ) X Y) :
    Match L π τ (X ∘ Sum.inl) (Y ∘ Sum.inl) := fun j i => hm j (.inl i)

theorem restrict_right {π τ : J → Equiv.Perm I} {σ υ : J → Equiv.Perm H}
    {X Y : I ⊕ H → V} (hm : Match L (parallel π σ) (parallel τ υ) X Y) :
    Match L σ υ (X ∘ Sum.inr) (Y ∘ Sum.inr) := fun j h => hm j (.inr h)

theorem parallel_defect [Fintype I] [Fintype H] (Q : QuadraticForm F V) (X Y : I ⊕ H → V) :
    defect Q X Y = defect Q (X ∘ Sum.inl) (Y ∘ Sum.inl) +
      defect Q (X ∘ Sum.inr) (Y ∘ Sum.inr) := by
  simp only [defect, Function.comp_apply, Fintype.sum_sum_type]
  abel

/-- A column map on the observed labels extends arbitrarily off the observed
set. The offset is the image of the anchor, which need not stay zero. -/
theorem column_map (X U : I → V)
    (he : ∀ j a b, L j (X a) = L j (X b) → L j (U a) = L j (U b))
    (lo : I) (zero : X lo = 0) :
    ∃ g : J → F → F, (∀ j, g j 0 = 0) ∧
      ∀ j i, g j (L j (X i)) = L j (U i) - L j (U lo) := by
  classical
  let g := fun (j : J) (c : F) =>
    if h : ∃ i, L j (X i) = c then L j (U h.choose) - L j (U lo) else 0
  have hg (j : J) (i : I) : g j (L j (X i)) = L j (U i) - L j (U lo) := by
    have exists_row : ∃ a, L j (X a) = L j (X i) := ⟨i,rfl⟩
    dsimp only [g]
    rw [dif_pos exists_row, he j _ _ exists_row.choose_spec]
  refine ⟨g, ?_, hg⟩
  intro j
  simpa [zero] using hg j lo

/-- A zero row and a row for each sample are enough to enforce the sample
constraints. Each of their images supplies the required extension. -/
theorem samples_respected {R : Finset V} {g : J → F → F} (X U : I → V)
    (idx : R → I) (rows : ∀ x, X (idx x) = x.val) (lo : I)
    (hz : ∀ j, g j 0 = 0)
    (hg : ∀ j i, g j (L j (X i)) = L j (U i) - L j (U lo)) :
    Respects L R g := by
  refine ⟨hz, ?_⟩
  intro v hv
  let x : R := ⟨v,hv⟩
  refine ⟨U (idx x) - U lo, fun j => ?_⟩
  rw [map_sub, ← hg, rows]

end PhaseDetection.Glue
