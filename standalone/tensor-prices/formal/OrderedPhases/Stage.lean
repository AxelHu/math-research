module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Noetherian.Basic
public import OrderedPhases.Separation
public import OrderedPhases.Words

@[expose] public section

/-!
# Finite stages and exact ordered lifting

One word can be arbitrarily long. A finite complete stage means that
the vectors of all words through that stage generate the full integral
lattice, not that every vector is the count of a single short word.
-/

namespace OrderedPhases

variable {X J D A : Type*} [AddCommGroup A] [DecidableEq X]
variable (L : J → X → D)

/-- All row counts realized by individual alternating words. -/
def attainable : AddSubgroup (X → ℤ) where
  carrier := {z | ∃ w : Word X, Cancels L w ∧ count w = z}
  zero_mem' := ⟨[],fun _ => rfl,rfl⟩
  add_mem' := by
    rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨v ++ w,fun j => by rw [readWord_append,hv j,hw j,one_mul],count_append _ _⟩
  neg_mem' := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨opposite w,fun j => by rw [readWord_opposite,hw j,inv_one],count_opposite w⟩

def short (d : ℕ) : Set (X → ℤ) :=
  {z | ∃ w : Word X, w.length ≤ d ∧ Cancels L w ∧ count w = z}

def stage (d : ℕ) : Submodule ℤ (X → ℤ) := Submodule.span ℤ (short L d)

theorem stage_mono : Monotone (stage L) := by
  intro d e h
  apply Submodule.span_mono
  rintro _ ⟨w,hw,hc,rfl⟩
  exact ⟨w,hw.trans h,hc,rfl⟩

theorem stage_zero : stage L 0 = ⊥ := by
  apply Submodule.span_eq_bot.mpr
  rintro _ ⟨w,hw,_,rfl⟩
  have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
  subst w
  rfl

theorem count_mem_stage {d : ℕ} {w : Word X} (hw : w.length ≤ d) (hc : Cancels L w) :
    count w ∈ stage L d := Submodule.subset_span ⟨w,hw,hc,rfl⟩

theorem stage_le_attainable (d : ℕ) : stage L d ≤ (attainable L).toIntSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,_,hc,rfl⟩
  exact ⟨w,hc,rfl⟩

/-- Tests only use the phases on freely trivial words. -/
def Passes (q : X → A) (d : ℕ) : Prop :=
  ∀ w : Word X, w.length ≤ d → Cancels L w → signed q w = 0

variable [Fintype X]

theorem passes_iff (q : X → A) (d : ℕ) : Passes L q d ↔ stage L d ≤ (eval q).ker := by
  constructor
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,hc,rfl⟩
    exact (eval_count q w).trans (h w hw hc)
  intro h w hw hc
  rw [← eval_count]
  exact h (count_mem_stage L hw hc)

/-- Noetherianity gives stabilization even on supports where lifting
fails. The limiting lattice can be a proper sublattice. -/
theorem stable : ∃ d, stage L d = (attainable L).toIntSubmodule := by
  let t : ℕ →o Submodule ℤ (X → ℤ) := ⟨stage L,stage_mono L⟩
  obtain ⟨d,hd⟩ := (monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℤ (X → ℤ))) t
  refine ⟨d,le_antisymm (stage_le_attainable L d) ?_⟩
  rintro _ ⟨w,hc,rfl⟩
  change count w ∈ t d
  rw [hd (max d w.length) (le_max_left _ _)]
  exact count_mem_stage L (le_max_right _ _) hc

variable [DecidableEq D]

def Lifts : Prop := ∀ z ∈ relations L, ∃ w : Word X, Cancels L w ∧ count w = z

def Complete (d : ℕ) : Prop := stage L d = relations L

theorem attainable_le : (attainable L).toIntSubmodule ≤ relations L := by
  rintro _ ⟨w,hc,rfl⟩
  exact hc.balanced

theorem stage_le (d : ℕ) : stage L d ≤ relations L :=
  (stage_le_attainable L d).trans (attainable_le L)

theorem lifts_iff : Lifts L ↔ ∃ d, Complete L d := by
  constructor
  · intro h
    obtain ⟨d,he⟩ := stable L
    exact ⟨d,he.trans (le_antisymm (attainable_le L) h)⟩
  rintro ⟨d,hd⟩ z hz
  rw [← show stage L d = relations L from hd] at hz
  exact stage_le_attainable L d hz

/-- A positive certificate at a fixed depth also controls every
divisible additive target, regardless of possible torsion. -/
theorem complete_iff [Fintype J] [Fintype D] (d : ℕ) :
    Complete L d ↔ ∀ q : X → UnitAddCircle, Passes L q d ↔ Local L q := by
  simp_rw [passes_iff,local_iff]
  constructor
  · intro h q
    rw [show stage L d = relations L from h]
  intro h
  exact le_antisymm (stage_le L d) ((lattice_le_iff (relations L) (stage L d)).mpr
    (fun q => (h q).mp))

end OrderedPhases
