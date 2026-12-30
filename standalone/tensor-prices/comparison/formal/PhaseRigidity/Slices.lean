module

public import PhaseRigidity.Spaces

@[expose] public section

/-!
# Slicing a grouped phase

The restrictions to a component are tested on pairs of copy slots.
Across distinct components a mixed difference must vanish outright.
-/

noncomputable section

namespace PhaseRigidity

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {V I : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)


variable {A : Type*} [AddCommGroup A] {ι : ZMod p →+ A}
variable [Fintype V] [∀ v, Fintype (J v)]

theorem factors_component [DecidableEq V] (v : V)
    {f : (I → ∀ w, X w) → A} (a : J v → (I → ZMod p) → A)
    (h : ∀ z, f z = ∑ j, a j (columns L I ⟨v,j⟩ z)) :
    Factors (columns L I) f := by
  refine ⟨fun j t => if he : j.1 = v then a (he ▸ j.2) t else 0, fun z => ?_⟩
  rw [Fintype.sum_sigma,Finset.sum_eq_single v]
  · simpa using h z
  · intro w _ hw
    simp [hw]
  · simp

theorem lift_component [DecidableEq V] (v : V) (i : I) {f : X v → A}
    (hf : Factors (readout (L v)) f) :
    Factors (columns L I) (fun z => f (z i v)) := by
  obtain ⟨a,ha⟩ := hf
  exact factors_component L v (fun j t => a j (t i)) (fun z => ha (z i v))

theorem lift_pair [DecidableEq V] (v : V) (i j : I) {f : X v × X v → A}
    (hf : Factors (pairs (readout (L v))) f) :
    Factors (columns L I) (fun z => f (z i v,z j v)) := by
  obtain ⟨a,ha⟩ := hf
  exact factors_component L v (fun k t => a k (t i,t j)) (fun z => ha (z i v,z j v))

/-- Normalized mixed difference, even for individual column functions
whose values at the origin may be nonzero. -/
def mixed {Y : Type*} [AddCommGroup Y] (h : Y → A) (x y : Y) : A :=
  polar h x y + h 0

@[simp] theorem mixed_zero_left {Y : Type*} [AddCommGroup Y] (h : Y → A) (x : Y) :
    mixed h 0 x = 0 := by simp [mixed,polar]

@[simp] theorem mixed_zero_right {Y : Type*} [AddCommGroup Y] (h : Y → A) (x : Y) :
    mixed h x 0 = 0 := by simp [mixed,polar]

variable (q : Phase ι (I → ∀ v, X v))

theorem columns_mixed (h : Factors (columns L I) q.value) :
    ∃ a : Sigma J → (I → ZMod p) → A, ∀ x y, polar q.value x y =
      ∑ j, mixed (a j) (columns L I j x) (columns L I j y) := by
  obtain ⟨a,ha⟩ := h
  have hzero : ∑ j, a j 0 = 0 := by simpa only [q.origin,columns_zero] using (ha 0).symm
  refine ⟨a,fun x y => ?_⟩
  simp only [mixed,polar,ha,columns_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    hzero,add_zero]

variable [DecidableEq V] [DecidableEq I]

/-- Necessary and sufficient tests on small slices of the total table. -/
structure Slices : Prop where
  internal : ∀ v i j, Factors (pairs (readout (L v)))
    (fun t => polar q.value (slot X v i t.1) (slot X v j t.2))
  cross : ∀ v w, v ≠ w → ∀ i j (x : X v) (y : X w),
    polar q.value (slot X v i x) (slot X w j y) = 0

theorem slices_of_factors (h : Factors (columns L I) q.value) : Slices L q := by
  obtain ⟨a,ha⟩ := columns_mixed L q h
  constructor
  · intro v i j
    refine ⟨fun k t => mixed (a ⟨v,k⟩) (Pi.single i t.1) (Pi.single j t.2),fun t => ?_⟩
    simp only [ha,Fintype.sum_sigma]
    rw [Finset.sum_eq_single v]
    · simp only [columns_slot,pairs,readout]
    · intro w _ hw
      simp only [columns_slot_ne L hw,mixed_zero_left,Finset.sum_const_zero]
    · simp
  intro v w hne i j x y
  rw [ha]
  refine Finset.sum_eq_zero fun ⟨u,k⟩ _ => ?_
  by_cases he : u = v
  · subst u
    rw [columns_slot_ne L hne,mixed_zero_right]
  rw [columns_slot_ne L he,mixed_zero_left]

end PhaseRigidity
