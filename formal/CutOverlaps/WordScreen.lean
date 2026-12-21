import CutOverlaps.Pieces

/-! Conditioning a finite word under the piecewise law is exactly
the path experiment screened on its block. The final independent
tail preserves the screening mass. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    {l k : ℕ}

def endAt (l : ℕ) (pos : Fin k → ℕ) (i : ℕ) :=
  if h : i < k then pos ⟨i,h⟩ else l

theorem ends_here (l : ℕ) (pos : Fin k → ℕ) :
    endAt l pos k = l := by
  simp [endAt]

def onWords (p : Process A) (l : ℕ) (pos : Fin k → ℕ) :=
  pieces p l (endAt l pos) k

def screen (m : ℕ) (E : Set (Word A l)) := block m l ⁻¹' E

theorem screen_measurable (m : ℕ) (E : Set (Word A l)) :
    MeasurableSet (screen m E) :=
  measurable_block m l (Set.toFinite E).measurableSet

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] in
theorem screen_reads (m : ℕ) (E : Set (Word A l)) :
    Screening m l (screen m E) := by
  intro x y eq
  simp only [screen,mem_preimage,eq]

variable (p : Process A) (m : ℕ) (pos : Fin k → ℕ) (E : Set (Word A l))

theorem screen_mass :
    (p.reference (locations m (endAt l pos)) (k+2)).real (screen m E) =
      (onWords p l pos).real E := by
  have last : locations m (endAt l pos) (k+1) = ((m+l:ℕ):ℤ) := by
    rw [locations,ends_here]
  rw [measureReal_def,measureReal_def,last_mass p last (screen_measurable m E) (screen_reads m E),
    onWords,←pieces_at p m, Measure.map_apply (measurable_block _ _) (Set.toFinite E).measurableSet]
  rfl

theorem screen_law :
    angleLaw p (locations m (endAt l pos)) (k+1) (screen m E) m l =
      ProbabilityTheory.cond (onWords p l pos) E := by
  ext U mU
  have mE := (Set.toFinite E).measurableSet
  rw [angleLaw,Measure.map_apply (measurable_block _ _) mU,cond_apply (screen_measurable m E),
    cond_apply mE,onWords,←pieces_at p m,Measure.map_apply (measurable_block _ _) mE,
    Measure.map_apply (measurable_block _ _) (mE.inter mU),preimage_inter]
  rfl

end CutOverlaps.Angles
