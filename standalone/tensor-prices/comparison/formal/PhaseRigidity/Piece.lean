module

public import PhaseRigidity.Relabel
public import PhaseRigidity.Spaces

@[expose] public section

/-!
# Centered alphabet permutations act separately on the components

The input bijection need not be linear. Its restriction to each
component is a bijection, and it is additive across disjoint components.
-/

noncomputable section

namespace PhaseRigidity

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {V I : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)


variable [DecidableEq V]

def piece (X : V → Type*) [∀ v, AddCommGroup (X v)] (v : V) (x : I → X v)
    (i : I) : ∀ w, X w := Pi.single v (x i)

theorem columns_piece (v : V) (j : J v) (x : I → X v) :
    columns L I ⟨v,j⟩ (piece X v x) = project (L v) j x := by
  ext i
  simp [columns,piece,singleRead,project]

theorem columns_piece_ne {v w : V} (h : w ≠ v) (j : J w) (x : I → X v) :
    columns L I ⟨w,j⟩ (piece X v x) = 0 := by
  ext i
  simp [columns,piece,singleRead,Pi.single_eq_of_ne h]

omit [∀ v, Module (ZMod p) (X v)] in
theorem piece_injective (v : V) : Function.Injective (piece (I := I) X v) := by
  intro x y h
  funext i
  simpa only [piece,Pi.single_eq_same] using congrFun (congrFun h i) v

omit [∀ v, Module (ZMod p) (X v)] in
theorem slot_piece [DecidableEq I] (v : V) (i : I) (x : X v) :
    slot X v i x = piece X v (Pi.single i x) := by
  funext a
  by_cases ha : a = i
  · subst a
    simp [slot,piece]
  simp [slot,piece,Pi.single_eq_of_ne ha]

omit [∀ v, Module (ZMod p) (X v)] in
theorem piece_add (v : V) (x y : I → X v) :
    piece X v (x+y) = piece X v x + piece X v y := by
  funext i
  simp [piece,Pi.single_add]

omit [DecidableEq V] in
theorem columns_injective (hs : Separates L) : Function.Injective (fun x j =>
    columns L I j x) := by
  intro x y h
  funext i
  exact hs.read (funext fun j => congrFun (congrFun h j) i)

structure Centered (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)
    (T : (I → ∀ v, X v) → I → ∀ v, X v)
    (e : Sigma J → (I → ZMod p) → I → ZMod p) : Prop where
  zero : T 0 = 0
  origin : ∀ j, e j 0 = 0
  inj : ∀ j, Function.Injective (e j)
  law : ∀ j x, columns L I j (T x) = e j (columns L I j x)

def part (X : V → Type*) [∀ v, AddCommGroup (X v)]
    (T : (I → ∀ v, X v) → I → ∀ v, X v) (v : V) (x : I → X v) (i : I) :=
  T (piece X v x) i v

namespace Centered

variable {L} {T : (I → ∀ v, X v) → I → ∀ v, X v}
  {e : Sigma J → (I → ZMod p) → I → ZMod p}

theorem restrict (h : Centered L T e) (v : V) :
    Relabel (L v) (part X T v) (fun j => e ⟨v,j⟩) := by
  refine ⟨fun j => h.origin ⟨v,j⟩,fun j => h.inj ⟨v,j⟩,fun j x => ?_⟩
  exact (h.law ⟨v,j⟩ (piece X v x)).trans (congrArg _ (columns_piece L v j x))

theorem image (h : Centered L T e) (hs : Separates L) (v : V) (x : I → X v) :
    T (piece X v x) = piece X v (part X T v x) := by
  apply columns_injective L hs
  funext ⟨w,j⟩
  dsimp only
  by_cases he : w = v
  · subst w
    rw [columns_piece]
    rfl
  rw [h.law,columns_piece_ne L he,h.origin,columns_piece_ne L he]

theorem disjoint (h : Centered L T e) (hs : Separates L) {v w : V} (hne : v ≠ w)
    (x : I → X v) (y : I → X w) :
    T (piece X v x + piece X w y) = T (piece X v x) + T (piece X w y) := by
  apply columns_injective L hs
  funext ⟨u,j⟩
  dsimp only
  rw [columns_add,h.law,h.law,h.law,columns_add]
  by_cases he : u = v
  · subst u
    rw [columns_piece_ne L hne,add_zero,h.origin,add_zero]
  rw [columns_piece_ne L he,zero_add,h.origin,zero_add]

theorem part_surjective [Fintype I] [∀ v, Fintype (X v)] (h : Centered L T e)
    (hs : Separates L) (v : V) : Function.Surjective (part X T v) := by
  apply Finite.surjective_of_injective
  intro x y he
  funext i
  apply hs v
  funext j
  have hw := congrArg (project (L v) j) he
  rw [(h.restrict v).law,(h.restrict v).law] at hw
  exact congrFun (h.inj ⟨v,j⟩ hw) i

end Centered

end PhaseRigidity
