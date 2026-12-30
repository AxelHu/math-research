module
public import CommutingLifts.CommutingLeavesExtension

/-!
# An integral test Lie ring for two commuting generators
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

variable {T : Type*} [AddCommGroup T]

/-- Shift the two strings forward and the centre of their ideal backward. -/
@[ext] structure TestRing (_a : ℕ → ℕ → T) where
  weight : ℤ
  first : StringModule
  second : StringModule
  centre : ℕ → T

namespace TestRing
variable {a : ℕ → ℕ → T}

def equiv : TestRing a ≃ ℤ × StringModule × StringModule × (ℕ → T) where
  toFun u := (u.weight, u.first, u.second, u.centre)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (TestRing a) := equiv.addCommGroup

@[simp] lemma add_mk (u v : TestRing a) :
    u + v = ⟨u.weight + v.weight, u.first + v.first, u.second + v.second,
      u.centre + v.centre⟩ := rfl

@[simp] lemma zero_mk : (0 : TestRing a) = ⟨0,0,0,0⟩ := rfl

instance : Bracket (TestRing a) (TestRing a) where
  bracket u v :=
    ⟨0,
     u.weight • step v.first - v.weight • step u.first,
     u.weight • step v.second - v.weight • step u.second,
     u.weight • down (T := T) v.centre - v.weight • down (T := T) u.centre +
       cross a u.first v.second - cross a v.first u.second⟩

@[simp] lemma lie_mk (u v : TestRing a) :
    ⁅u,v⁆ =
      ⟨0,
       u.weight • step v.first - v.weight • step u.first,
       u.weight • step v.second - v.weight • step u.second,
       u.weight • down (T := T) v.centre - v.weight • down (T := T) u.centre +
         cross a u.first v.second - cross a v.first u.second⟩ := rfl

set_option maxHeartbeats 600000 in
instance : LieRing (TestRing a) where
  add_lie _ _ _ := by
    apply TestRing.ext <;> simp [add_smul] <;> abel
  lie_add _ _ _ := by
    apply TestRing.ext <;> simp [add_smul] <;> abel
  lie_self _ := by simp
  leibniz_lie u v w := by
    apply TestRing.ext <;>
      simp [down_cross, smul_add, smul_sub, smul_smul, mul_comm]
    abel

variable (a)
def X : TestRing a := ⟨1,0,0,0⟩
def A (i : ℕ) : TestRing a := ⟨0, basisElt i, 0, 0⟩
def B (j : ℕ) : TestRing a := ⟨0, 0, basisElt j, 0⟩

theorem raised_A (i : ℕ) : raised (X a) (A a 0) i = A a i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [raised, ih]; simp [X, A]

theorem raised_B (j : ℕ) : raised (X a) (B a 0) j = B a j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [raised, ih]; simp [X, B]

def readout : TestRing a →+ T where
  toFun u := u.centre 0
  map_zero' := rfl
  map_add' _ _ := rfl

lemma readout_apply (u : TestRing a) : readout a u = u.centre 0 := rfl

theorem readout_A_B (i j : ℕ) : readout a ⁅A a i, B a j⁆ = a i j := by
  simp [readout_apply, A, B]

theorem leaves (h : Admissible a) : ⁅A a 0,B a 0⁆ = 0 := by
  simp [A, B, cross_zero a h]

theorem readout_A (h : Admissible a) (u : TestRing a) :
    readout a ⁅A a 0,u⁆ = 0 := by
  simp [readout_apply, A, cross_left a h]

theorem readout_B (h : Admissible a) (u : TestRing a) :
    readout a ⁅B a 0,u⁆ = 0 := by
  simp [readout_apply, B, cross_right a h]

end TestRing

end CommutingLeaves

end
end CommutingLifts
