module
public import CommutingLifts.PowerBridgeFactors

/-!
# Two-point polynomial evaluation on the unretained roots
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PowerBridge

open Finset
open scoped Classical

namespace Divided

variable {R ι : Type*} [CommRing R] (z : ι → R)

/-- Divided difference of a product of monic linear factors.
No assumption about distinctness or non-zero-divisors is needed in the definition. -/
def value (x : R) (l : List ι) : R := (l.map (fun i => x - z i)).prod

def delta (x y : R) : List ι → R
  | [] => 0
  | i :: l => value z y l + (x - z i) * delta x y l

theorem telescope (x y : R) (l : List ι) :
    (x - y) * delta z x y l = value z x l - value z y l := by
  induction l with
  | nil => simp [value, delta]
  | cons i l ih =>
    change (x - y) * (value z y l + (x - z i) * delta z x y l) =
      (x - z i) * value z x l - (y - z i) * value z y l
    rw [mul_add, mul_left_comm _ (x - z i), ih]
    ring

theorem at_root (i : ι) (l : List ι) (hi : i ∈ l) : value z (z i) l = 0 := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    change (z i - z j) * value z (z i) l = 0
    rcases List.mem_cons.mp hi with hij|hil
    · simp [hij]
    · simp [ih hil]

theorem distinct {i j : ι} (h : i ≠ j) (l : List ι) (hi : i ∈ l) (hj : j ∈ l) :
    delta z (z i) (z j) l = 0 := by
  induction l with
  | nil => contradiction
  | cons k l ih =>
    rw [delta]
    rcases List.mem_cons.mp hi with hik|hil
    · subst k
      rw [at_root z j l ((List.mem_cons.mp hj).resolve_left (Ne.symm h)), sub_self,
        zero_mul, add_zero]
    rcases List.mem_cons.mp hj with hjk|hjl
    · subst k
      rw [telescope, at_root z i l hil]
      ring
    · rw [at_root z j l hjl, ih hil hjl, mul_zero, add_zero]

variable [DecidableEq ι]

theorem value_gap (i : ι) (l : List ι) (h : l.Nodup) :
    value z (z i) l = Lines.gap z i l.toFinset := by
  induction l with
  | nil => simp [value, Lines.gap]
  | cons k l ih =>
    have hn := List.nodup_cons.mp h
    rw [List.toFinset_cons, Lines.gap_insert _ _ _ _ (by simpa using hn.1),
      ← ih hn.2]
    rfl

theorem equal (i : ι) (l : List ι) (h : l.Nodup) (hi : i ∈ l) :
    delta z (z i) (z i) l = Lines.gap z i (l.toFinset.erase i) := by
  induction l with
  | nil => contradiction
  | cons k l ih =>
    have hn := List.nodup_cons.mp h
    rw [delta, List.toFinset_cons]
    rcases List.mem_cons.mp hi with hik|hil
    · subst k
      rw [sub_self, zero_mul, add_zero, erase_insert (by simpa using hn.1),
        value_gap _ _ _ hn.2]
    · have hki : k ≠ i := by rintro rfl; exact hn.1 hil
      have he : (insert k l.toFinset).erase i = insert k (l.toFinset.erase i) := by
        ext t
        by_cases e : t = k
        · subst t
          simp [hki]
        · simp [e]
      rw [at_root z i l hil, zero_add, ih hn.2 hil, he, Lines.gap_insert]
      simp [hn.1]

variable [Fintype ι]

theorem retained (S : Finset ι) (i j : ι) (hi : i ∉ S) (hj : j ∉ S) :
    delta z (z i) (z j) Sᶜ.toList =
    if i = j then Lines.gap z i (insert i S)ᶜ else 0 := by
  have hi' : i ∈ Sᶜ.toList := by simp [hi]
  have hj' : j ∈ Sᶜ.toList := by simp [hj]
  split
  next h =>
    subst j
    have he : Sᶜ.erase i = (insert i S)ᶜ := by
      ext t
      simp
    rw [equal z i _ (nodup_toList _) hi', toList_toFinset, he]
  next h => exact distinct z h _ hi' hj'

end Divided

end PowerBridge

end
end CommutingLifts
