module

public import PhaseRigidity.Phase

@[expose] public section

/-!
# Aligned column families and grouped inputs

Each component has its own vector space and its own labeled columns.
A single matrix on the copy indices acts on the whole component.
-/

noncomputable section

namespace PhaseRigidity

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {V I : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)


def Separates : Prop := ∀ v, Function.Injective (fun x j => L v j x)

def singleRead (j : Sigma J) (x : ∀ v, X v) : ZMod p := L j.1 j.2 (x j.1)

def columns (I : Type*) (j : Sigma J) (z : I → ∀ v, X v) : I → ZMod p :=
  fun i => singleRead L j (z i)

theorem columns_add (j : Sigma J) (x y : I → ∀ v, X v) :
    columns L I j (x+y) = columns L I j x + columns L I j y := by
  ext i
  simp [columns,singleRead]

theorem columns_zero (j : Sigma J) : columns L I j 0 = 0 := by
  ext i
  simp [columns,singleRead]

theorem Separates.read {L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p} (hs : Separates L) :
    Function.Injective (fun x j => singleRead L j x) := by
  intro x y h
  exact funext fun v => hs v (funext fun j => congrFun h ⟨v,j⟩)

section Slot

variable [DecidableEq V] [DecidableEq I]

def slot (X : V → Type*) [∀ v, AddCommGroup (X v)] (v : V) (i : I) (x : X v) :
    I → ∀ v, X v := Pi.single i (Pi.single v x)

def slotLinear (X : V → Type*) [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
    (v : V) (i : I) : X v →ₗ[ZMod p] (I → ∀ v, X v) :=
  (LinearMap.single (ZMod p) (fun _ : I => ∀ w, X w) i).comp (LinearMap.single (ZMod p) X v)

theorem slotLinear_apply (v : V) (i : I) (x : X v) :
    slotLinear (p := p) X v i x = slot X v i x := rfl

theorem columns_slot (v : V) (i : I) (x : X v) (j : J v) :
    columns L I ⟨v,j⟩ (slot X v i x) = Pi.single i (L v j x) := by
  ext u
  by_cases h : u = i
  · subst u
    simp [slot,columns,singleRead]
  simp [slot,columns,singleRead,Pi.single_eq_of_ne h]

theorem columns_slot_ne {v w : V} (h : w ≠ v) (i : I) (x : X v) (j : J w) :
    columns L I ⟨w,j⟩ (slot X v i x) = 0 := by
  ext u
  by_cases hu : u = i
  · subst u
    simp [slot,columns,singleRead,Pi.single_eq_of_ne h]
  simp [slot,columns,singleRead,Pi.single_eq_of_ne hu]

omit [∀ v, Module (ZMod p) (X v)] in
theorem slot_sum [Fintype I] [Fintype V] (z : I → ∀ v, X v) :
    ∑ a : I × V, slot X a.2 a.1 (z a.1 a.2) = z := by
  rw [Fintype.sum_prod_type]
  have h (i : I) : ∑ v, slot X v i (z i v) = Pi.single i (z i) := by
    funext u
    by_cases hu : u = i
    · subst u
      simp only [Finset.sum_apply,slot,Pi.single_eq_same,Finset.univ_sum_single]
    simp [Finset.sum_apply,slot,Pi.single_eq_of_ne hu]
  simp_rw [h,Finset.univ_sum_single]

end Slot

variable [Fintype I] (U : V → Matrix I I (ZMod p))

def act (X : V → Type*) [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
    (U : V → Matrix I I (ZMod p)) :
    (I → ∀ v, X v) →ₗ[ZMod p] (I → ∀ v, X v) where
  toFun z i v := ∑ a, U v i a • z a v
  map_add' x y := by
    ext i v
    simp [smul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    ext i v
    simp [Finset.smul_sum,smul_comm c]

theorem columns_act (z : I → ∀ v, X v) (j : Sigma J) :
    columns L I j (act X U z) = (U j.1).mulVec (columns L I j z) := by
  ext i
  simp [columns,singleRead,act,mulVec,dotProduct]

theorem act_slot [DecidableEq V] [DecidableEq I] (v : V) (i : I) (x : X v) (a : I) :
    act X U (slot X v i x) a = U v a i • (Pi.single v x : ∀ v, X v) := by
  funext w
  change (∑ j, U w a j • slot X v i x j w) = _
  rw [Finset.sum_eq_single i]
  · by_cases h : w = v
    · subst w
      simp [slot]
    simp [slot,Pi.single_eq_of_ne h]
  · intro j _ hj
    simp [slot,Pi.single_eq_of_ne hj]
  · simp

theorem act_injective [DecidableEq I] (hs : Separates L) (hu : ∀ v, IsUnit (U v)) :
    Function.Injective (act X U) := by
  intro x y h
  funext i
  apply hs.read
  funext j
  apply congrFun (Matrix.mulVec_injective_of_isUnit (hu j.1)
    (show (U j.1).mulVec (columns L I j x) = (U j.1).mulVec (columns L I j y) by
      rw [← columns_act,← columns_act,h])) i

end PhaseRigidity
