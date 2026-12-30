module

public import OrderedPhases.Obstruction

@[expose] public section

/-!
# The reference-letter model

The normalized symbols indexed by non-reference letters generate a
free group. Returning to the full alphabet restores the reference
letter exactly because each block has a positive and a negative row.
-/

namespace OrderedPhases

variable {X D J G : Type*} [Group G] (L : J → X → D)

def code (u : D → G) (x : X) (j : J) := u (L j x)

theorem coordinate (u : D → G) (w : Word X) (j : J) :
    readWord (code L u) w j =
      FreeGroup.lift u (readWord (rows L) w j) := by
  rw [read_apply,read_apply,map_readWord]
  simp only [code,rows,FreeGroup.lift_apply_of]

theorem enters_commutator [Fintype X] [DecidableEq X] [DecidableEq D] [Fintype D]
    (u : D → G) {w : Word X} (hz : count w ∈ relations L) (j : J) :
    readWord (code L u) w j ∈ commutator G := by
  rw [coordinate]
  have h := (balanced_iff L w).mp hz j
  have he : (commutator (FreeGroup D)).map (FreeGroup.lift u) ≤ commutator G := by
    rw [commutator_def,commutator_def,Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact he (Subgroup.mem_map.mpr ⟨_,h,rfl⟩)

abbrev Letters (b : D) := {s : D // s ≠ b}

def symbol [DecidableEq D] (b : D) (s : D) : FreeGroup (Letters b) :=
  if h : s = b then 1 else FreeGroup.of ⟨s,h⟩

def restore (b : D) : FreeGroup (Letters b) →* FreeGroup D :=
  FreeGroup.lift fun s => FreeGroup.of s.val * (FreeGroup.of b)⁻¹

theorem restore_symbol [DecidableEq D] (b s : D) :
    restore b (symbol b s) = FreeGroup.of s * (FreeGroup.of b)⁻¹ := by
  by_cases h : s = b
  · subst s
    simp [symbol]
  simp [symbol,restore,h]

/-- A left inverse on normalized letters suffices to detect free
cancellation in the original alphabet. -/
theorem restore_word {u : D → G} (b : D) (f : G →* FreeGroup D)
    (h : ∀ s, f (u s) = FreeGroup.of s * (FreeGroup.of b)⁻¹)
    (w : Word X) (hw : readWord (code L u) w = 1) : Cancels L w := by
  intro j
  have he := congrArg f (congrFun hw j)
  rw [read_apply,map_readWord,Pi.one_apply,map_one] at he
  simp only [code,h] at he
  rwa [← normalize _ (FreeGroup.of b)]

theorem symbol_iff [DecidableEq D] (b : D) (w : Word X) :
    readWord (code L (symbol b)) w = 1 ↔ Cancels L w := by
  refine ⟨restore_word L b (restore b) (restore_symbol b) w,fun h => ?_⟩
  funext j
  rw [coordinate,(rows_iff L w).mpr h]
  simp

end OrderedPhases
