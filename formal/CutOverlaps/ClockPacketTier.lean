import CutOverlaps.ClockPacketTree
import CutOverlaps.ClockPacketGapMean

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components Decision
open scoped Classical
variable {K : Set unitInterval} (q : Source K) {l m L : ℕ}

variable {d v j k t : ℕ}

def samples (l : ℕ) (z : Fin d → ℝ) (x : Path q.A) (i : Fin d) :=
  composeMaps q.f l x (z i)

theorem sample_index (l : ℕ) (z : Fin d → ℝ) (v : ℕ) :
    Indexing (words q.A l) (fun x i => digit v 0 (samples q l z x i)) := by
  intro x y h
  funext i
  simp only [samples,maps_agree q.f l (x := y) (y := x) h]

def tier (k t j : ℕ) (z : Fin d → ℝ) (v : ℕ) :=
  (start q k t j).pair (Signal.recording (sample_index q (k+t) z v))

theorem tier_known (k t j : ℕ) (z : Fin d → ℝ) (v : ℕ) :
    (words q.A (k+t)).refines (tier q k t j z v) :=
  (start_known q _ _ _).pair (Signal.records (sample_index _ _ _ _))

theorem inspected (k t j : ℕ) (z : Fin d → ℝ) (v : ℕ) :
    Inspect (start q k t j) (tier q k t j z v) (samples q (k+t) z) v := by
  intro x y
  constructor
  · intro h
    exact ⟨h.1,fun i => congrFun (show (fun i => digit v 0 (samples q (k+t) z y i)) =
      (fun i => digit v 0 (samples q (k+t) z x i)) from h.2) i⟩
  exact fun h => ⟨h.1,funext h.2⟩

theorem numbered (l : ℕ) {R : Cells (Path q.A)} (know : (words q.A l).refines R) :
    ∃ F : Word q.A l → ℕ, (∀ w u, F w = F u →
      MobiusOverlaps.Cuts.extend w ∈ R.atPoint (MobiusOverlaps.Cuts.extend u)) ∧
      price (row q l) F = entropy q.paths univ R (blank _) := by
  let code (x : Path q.A) : R.parts := ⟨R.atPoint x,R.finite.mem_toFinset.mpr (mem_range_self _)⟩
  let n := fun x => (Fintype.equivFin R.parts (code x)).val
  have iff (x y) : n y = n x ↔ y ∈ R.atPoint x := by
    constructor
    · intro a
      have h : R.atPoint y = R.atPoint x :=
        congrArg Subtype.val ((Fintype.equivFin R.parts).injective (Fin.ext a))
      rw [←h]
      exact R.mem _
    intro h
    exact congrArg (fun a => (Fintype.equivFin R.parts a).val) (Subtype.ext (R.stable h))
  let F := fun w : Word q.A l => n (MobiusOverlaps.Cuts.extend w)
  have e (x : Path q.A) : F (block 0 l x) = n x :=
    (iff _ _).mpr (know _ (read_extend _))
  have same : (Dictionary.label F).read (measurable_block 0 l) = R := by
    apply Cells.ext
    intro x
    ext y
    change F (block 0 l y) = F (block 0 l x) ↔ _
    rw [e,e]
    exact iff x y
  refine ⟨F,fun _ _ h => (iff _ _).mp h,?_⟩
  have h := read_entropy (measurable_block 0 l) q.paths (Dictionary.label F) (blank _)
  rw [same] at h
  exact h.symm

end DistinctPressure.PacketGain.Clock
