import ConicDetection.Five

/-!
# A chart for any injective five-site wiring

A common relabelling of the input makes the missing permutation the
reflection j ↦ 2 − j. The three translations and the other two reflections
give five pairwise distinct sites.
-/

namespace ConicDetection.Three.Five

open Equiv.Perm

variable {J F : Type*}

def missing : Index := .inr 2

def twist (e : Labeling J) : S3 := e none * (wiring missing)⁻¹

def label (e : Labeling J) (a : Index) := twist e * wiring a

theorem label_bijective (e : Labeling J) : Function.Bijective (label e) :=
  (Equiv.mulLeft (twist e)).bijective.comp wiring_bijective

@[simp]
theorem label_missing (e : Labeling J) : label e missing = e none := by
  rw [label, twist, inv_mul_cancel_right]

noncomputable def slot (e : Labeling J) (a : Index) : J :=
  site e (Classical.choose (changed_site e 0)) (label e a)

theorem arranged (e : Labeling J) {a : Index} (ha : a ≠ missing) :
    firstPerm e (slot e a) = label e a := by
  have h : label e a ≠ e none := by
    rw [← label_missing]
    exact (label_bijective e).1.ne ha
  obtain ⟨_|j,hj⟩ := e.surjective (label e a)
  · exact (h hj.symm).elim
  · simp [slot, site, firstPerm, ← hj]

theorem covered (e : Labeling J) (j : J) :
    ∃ a : Index, a ≠ missing ∧ slot e a = j := by
  obtain ⟨a,ha⟩ := (label_bijective e).2 (firstPerm e j)
  have h : a ≠ missing := by
    rintro rfl
    exact firstPerm_ne e j (ha.symm.trans (label_missing e))
  exact ⟨a,h,firstPerm_injective e ((arranged e h).trans ha)⟩

theorem slot_ne (e : Labeling J) {a b : Index} (ha : a ≠ missing) (hb : b ≠ missing)
    (hne : a ≠ b) : slot e a ≠ slot e b := by
  intro h
  apply (label_bijective e).1.ne hne
  rw [← arranged e ha, ← arranged e hb, h]

theorem opposite_slot (e : Labeling J) (j : J)
    (h : sign (firstPerm e j) ≠ sign (e none)) :
    ∃ i, slot e (.inl i) = j := by
  obtain ⟨a,ha,rfl⟩ := covered e j
  cases a with
  | inl i => exact ⟨i,rfl⟩
  | inr i =>
    apply (h ?_).elim
    rw [arranged e ha, ← label_missing e]
    simp [label,missing]

theorem left_opposite (e : Labeling J) (i : Fin 3) :
    sign (firstPerm e (slot e (.inl i))) ≠ sign (e none) := by
  rw [arranged e (show Sum.inl i ≠ missing by simp [missing]), ← label_missing e]
  simp only [label, missing, map_mul, sign_left, sign_right, ne_eq]
  exact fun h => (by decide : (1 : ℤˣ) ≠ -1) (mul_left_cancel h)

noncomputable def left (e : Labeling J) (p : J → Option F) (i : Fin 3) : Option F :=
  p (slot e (.inl i))

noncomputable def right (e : Labeling J) (p : J → Option F) (i : Fin 3) : Option F :=
  p (slot e (.inr i))

theorem left_injective (e : Labeling J) {p : J → Option F} (hp : Function.Injective p) :
    Function.Injective (left e p) := by
  intro i j h
  by_contra hne
  exact slot_ne e (a := .inl i) (b := .inl j) (by simp [missing]) (by simp [missing])
    (by simp [hne]) (hp h)

theorem right_distinct (e : Labeling J) {p : J → Option F} (hp : Function.Injective p) :
    right e p 0 ≠ right e p 1 :=
  hp.ne (slot_ne e (a := .inr 0) (b := .inr 1) (by decide) (by decide) (by decide))

theorem across (e : Labeling J) {p : J → Option F} (hp : Function.Injective p)
    (i k : Fin 3) (hk : k ≠ 2) : left e p i ≠ right e p k :=
  hp.ne (slot_ne e (a := .inl i) (b := .inr k) (by simp [missing]) (by simp [missing,hk])
    (by simp))

end ConicDetection.Three.Five
