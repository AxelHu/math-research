module
public import CommutingLifts.CommutingLeavesPascal

/-!
# The two strings and their central commutator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

/-- One copy of a string `a, [x,a], [x,[x,a]], ...`. -/
abbrev StringModule := ℕ →₀ ℤ

def basisElt (i : ℕ) : StringModule := Finsupp.single i 1

theorem free_ext {T : Type*} [AddCommGroup T] {f g : StringModule →ₗ[ℤ] T}
    (h : ∀ i, f (basisElt i) = g (basisElt i)) : f = g := by
  refine Finsupp.lhom_ext' fun i => ?_
  exact LinearMap.ext_ring (h i)

theorem basis_induction {P : StringModule → Prop} (v : StringModule)
    (hz : P 0) (ha : ∀ u w, P u → P w → P (u+w))
    (hb : ∀ i (k : ℤ), P (k • basisElt i)) : P v := by
  induction v using Finsupp.induction_linear with
  | zero => exact hz
  | add u w hu hw => exact ha u w hu hw
  | single i k => simpa [basisElt, ← Finsupp.single_smul] using hb i k

variable {T : Type*} [AddCommGroup T]

theorem lift_basis {ι : Type*} (a : ι → T) (i : ι) :
    Finsupp.lift T ℤ ι a (Finsupp.single i 1) = a i := by
  rw [Finsupp.lift_apply, Finsupp.sum_single_index (by simp), one_smul]

def step : StringModule →ₗ[ℤ] StringModule :=
  Finsupp.lift _ ℤ _ fun i => basisElt (i+1)

@[simp] theorem step_basis (i : ℕ) : step (basisElt i) = basisElt (i+1) :=
  lift_basis (fun i => basisElt (i+1)) i

def down : (ℕ → T) →ₗ[ℤ] (ℕ → T) where
  toFun u i := u (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (a : ℕ → ℕ → T)

/-- The sequence of the iterated derivatives of the commutator. -/
def jet (i j k : ℕ) : T := diagonal (fun r s => a (i+r) (j+s)) k

@[simp] theorem jet_zero (i j : ℕ) : jet a i j 0 = a i j := by
  simp [jet]

theorem down_jet (i j : ℕ) :
    down (T := T) (jet a i j) = jet a (i+1) j + jet a i (j+1) := by
  ext k
  change jet a i j (k+1) = jet a (i+1) j k + jet a i (j+1) k
  unfold jet
  rw [diagonal_step]
  simp [Nat.add_comm, Nat.add_left_comm]

def cross : StringModule →ₗ[ℤ] StringModule →ₗ[ℤ] (ℕ → T) :=
  Finsupp.lift _ ℤ _ fun i => Finsupp.lift _ ℤ _ (jet a i)

@[simp] theorem cross_basis (i j : ℕ) :
    cross a (basisElt i) (basisElt j) = jet a i j := by
  unfold cross basisElt
  rw [lift_basis, lift_basis]

theorem down_cross (u v : StringModule) :
    down (T := T) (cross a u v) = cross a (step u) v + cross a u (step v) := by
  induction u using basis_induction with
  | hz => simp
  | ha u w hu hw => simp [hu, hw]; abel
  | hb i z =>
    induction v using basis_induction with
    | hz => simp
    | ha u w hu hw => simp only [map_add, hu, hw]; abel
    | hb j t =>
      simp only [map_smul, LinearMap.smul_apply, step_basis, cross_basis, down_jet, smul_add]

theorem cross_zero (h : Admissible a) :
    cross a (basisElt 0) (basisElt 0) = 0 := by
  rw [cross_basis]
  ext k
  simpa [jet] using h.relations k

theorem cross_left (h : Admissible a) (v : StringModule) :
    cross a (basisElt 0) v 0 = 0 := by
  induction v using basis_induction with
  | hz => simp
  | ha u w hu hw => simp [hu, hw]
  | hb i z => simp [h.left]

theorem cross_right (h : Admissible a) (u : StringModule) :
    cross a u (basisElt 0) 0 = 0 := by
  induction u using basis_induction with
  | hz => simp
  | ha u w hu hw => simp [hu, hw]
  | hb i z => simp [h.right]

end CommutingLeaves

end
end CommutingLifts
