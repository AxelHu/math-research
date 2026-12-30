module
public import CommutingLifts.CommutingLeavesCotangent
public import CommutingLifts.CommutingLeavesAdjoint
public import CommutingLifts.CommutingLeavesJet

/-!
# Simultaneous tests on all multidegrees of the four-generator Lie ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

inductive Node where
  | centre | red | blue | tip
  deriving DecidableEq

inductive Commuting : Node → Node → Prop
  | rb : Commuting .red .blue
  | rt : Commuting .red .tip
  | bt : Commuting .blue .tip

abbrev Hub := Presented Commuting

def X : Hub := letter Commuting .centre
def A : Hub := letter Commuting .red
def B : Hub := letter Commuting .blue
def C : Hub := letter Commuting .tip

theorem rb : ⁅A,B⁆ = 0 := commute Commuting.rb
theorem rt : ⁅A,C⁆ = 0 := commute Commuting.rt
theorem bt : ⁅B,C⁆ = 0 := commute Commuting.bt

def symbol (i j : ℕ) : Killing Hub := pair ⁅raised X A i, raised X B j⁆ C

theorem symbol_admissible : Admissible symbol where
  left j := by
    change pair ⁅A,raised X B j⁆ C = 0
    rw [symmetric, ← invariant, ← lie_skew C A, rt]
    simp [pair]
  right i := by
    change pair ⁅raised X A i, B⁆ C = 0
    rw [invariant, bt]
    simp [pair]
  relations n := by
    have h := congrArg (rightFixed C) (raised_bracket X A B n)
    rw [rb, raised_zero, map_zero] at h
    simpa [diagonal, symbol, rightFixed_apply] using h.symm

variable {T : Type*} [AddCommGroup T] (a : ℕ → ℕ → T)

def assign : Node → Double (TestRing a) T
  | .centre => Double.baseIn (TestRing.X a)
  | .red => Double.baseIn (TestRing.A a 0)
  | .blue => Double.baseIn (TestRing.B a 0)
  | .tip => Double.costIn (TestRing.readout a)

theorem check_relations (h : Admissible a) (i j : Node) (e : Commuting i j) :
    ⁅assign a i, assign a j⁆ = 0 := by
  cases e with
  | rb =>
    rw [assign, assign, Double.base_bracket, TestRing.leaves a h]
    rfl
  | rt => exact Double.commute_cost _ _ (TestRing.readout_A a h)
  | bt => exact Double.commute_cost _ _ (TestRing.readout_B a h)

def evaluate (h : Admissible a) : Hub →ₗ⁅ℤ⁆ Double (TestRing a) T :=
  realize Commuting (assign a) (check_relations a h)

variable (h : Admissible a)

theorem eval_red (i : ℕ) :
    evaluate a h (raised X A i) = Double.baseIn (TestRing.A a i) := by
  rw [← TestRing.raised_A]
  induction i with
  | zero => exact realize_letter Commuting (assign a) (check_relations a h) .red
  | succ i ih =>
    rw [raised, LieHom.map_lie, ih, raised]
    have ex : evaluate a h X = Double.baseIn (TestRing.X a) :=
      realize_letter Commuting (assign a) (check_relations a h) .centre
    rw [ex, Double.base_bracket]

theorem eval_blue (i : ℕ) :
    evaluate a h (raised X B i) = Double.baseIn (TestRing.B a i) := by
  rw [← TestRing.raised_B]
  induction i with
  | zero => exact realize_letter Commuting (assign a) (check_relations a h) .blue
  | succ i ih =>
    rw [raised, LieHom.map_lie, ih, raised]
    have ex : evaluate a h X = Double.baseIn (TestRing.X a) :=
      realize_letter Commuting (assign a) (check_relations a h) .centre
    rw [ex, Double.base_bracket]

theorem eval_tip : evaluate a h C = Double.costIn (TestRing.readout a) :=
  realize_letter Commuting (assign a) (check_relations a h) .tip

def orderedTest : Ordered Hub →ₗ[ℤ] T :=
  let f := evaluate a h
  fromOrdered (LinearMap.mk₂ ℤ (fun x y => Double.ordered (f x) (f y))
    (by intros; rw [map_add, map_add, LinearMap.add_apply])
    (by intros; rw [map_zsmul, map_smul, LinearMap.smul_apply])
    (by intros; rw [map_add, map_add]) (by intros; rw [map_zsmul, map_smul])) (by
      intro x y z
      simp only [LinearMap.mk₂_apply, LieHom.map_lie]
      exact Double.adjoint _ _ _)

theorem detects (i j : ℕ) : orderedTest a h (toOrdered Hub (symbol i j)) = a i j := by
  rw [symbol, toOrdered_pair, map_add]
  simp only [orderedTest, fromOrdered_slot, LinearMap.mk₂_apply, LieHom.map_lie,
    eval_red, eval_blue, Double.base_bracket, eval_tip, Double.ordered_apply]
  change TestRing.readout a ⁅TestRing.A a i, TestRing.B a j⁆ + 0 = _
  rw [TestRing.readout_A_B, add_zero]

end CommutingLeaves

end
end CommutingLifts
