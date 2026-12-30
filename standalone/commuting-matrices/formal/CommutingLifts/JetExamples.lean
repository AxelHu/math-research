module
public import CommutingLifts.JetLift
public import CommutingLifts.ModFour

/-!
# First jets which cannot lift with their base points
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix

/-- The lists record (row,column) with indices starting at one. -/
def sparse (n : ℕ) (entries : List (ℕ × ℕ)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if (i.val+1,j.val+1) ∈ entries then 1 else 0

def point8 : Triple (Fin 8) (ZMod 2) :=
  (sparse 8 [(4,6),(5,6)],
   sparse 8 [(2,1),(4,3),(5,7),(7,6)],
   sparse 8 [(3,1),(4,2),(4,8),(5,3),(5,8),(8,6)])

def vector8 : Triple (Fin 8) (ZMod 2) :=
  (sparse 8 [(1,6),(2,8),(3,8),(7,8),(8,7),(8,8)],
   sparse 8 [(2,5),(6,8),(8,5)],
   sparse 8 [(1,8),(2,4),(6,7),(7,5),(8,4)])

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 12000 in
theorem eight : Jet point8 vector8 ∧ quad point8 vector8 = 1 := by
  unfold Jet IsCommuting Commute SemiconjBy
  decide +kernel

def point12 : Triple (Fin 12) (ZMod 2) :=
  (sparse 12 [(4,1),(8,2),(9,3)],
   sparse 12 [(2,1),(5,2),(6,3),(8,4),(9,5),(10,6),(11,7)],
   sparse 12 [(3,1),(6,2),(7,3),(9,4),(10,5),(11,6),(12,7)])

def vector12 : Triple (Fin 12) (ZMod 2) :=
  (sparse 12 [(4,5),(5,6),(6,7),(9,10),(10,11),(11,12)],
   sparse 12 [(2,5),(4,8),(5,9)],
   sparse 12 [(5,8),(6,9)])

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 24000 in
theorem twelve : Jet point12 vector12 ∧ quad point12 vector12 = 1 := by
  unfold Jet IsCommuting Commute SemiconjBy
  decide +kernel

private lemma units_four (x : ZMod (2^2)) (hx : modPrime 2 x ≠ 0) :
    IsUnit x := by
  have hr : ∀ a, modPrime 2 a ≠ 0 → a * a = 1 := by decide +kernel
  exact ⟨⟨x,x,hr x hx,hr x hx⟩,rfl⟩

theorem contrast {I : Type*} [Fintype I] {T V : Triple I (ZMod 2)}
    (h : Jet T V ∧ quad T V = 1) :
    HasLift (modPrime 2) T ∧ ¬ JetLift (modPrime 2) T V ∧
    ¬ ∃ W, deriv T W + equations V = 0 := by
  have hn : quad T V ≠ 0 := by rw [h.2]; exact one_ne_zero
  exact ⟨lift_three (modPrime_extension 2) h.1.1,
    no_jet (modPrime 2) units_four (by decide) hn,
    fun ⟨_, hw⟩ => hn (quad_second h.1.1 hw)⟩

theorem point_eight :
    HasLift (modPrime 2) point8 ∧ ¬ JetLift (modPrime 2) point8 vector8 ∧
    ¬ ∃ W, deriv point8 W + equations vector8 = 0 :=
  contrast eight

theorem point_twelve :
    HasLift (modPrime 2) point12 ∧ ¬ JetLift (modPrime 2) point12 vector12 ∧
    ¬ ∃ W, deriv point12 W + equations vector12 = 0 :=
  contrast twelve

end Jets

end
end CommutingLifts
