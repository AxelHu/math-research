module
public import CommutingLifts.CumulantsFunctor
public import CommutingLifts.CumulantsTerms
public import CommutingLifts.CumulantsEuler

/-!
# The finite degree summand and its two commuting maps
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System

open Chains Coordinate Matrix Degree
open scoped Classical

variable {s : ℕ} {I J K : Type*} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    [CommRing K] [IsDomain K] (F : System K s I) (G : System K s J)

variable (w : Part s → I → ℕ) (d : ℕ)

abbrev Token (n : ℕ) :=
  (l : Cell (Part s) n) × (i : I) × Mon (Fin s) (w (l.val.headD ⊤) i) d

abbrev Term (K : Type*) (n : ℕ) := Token w d n → K

def push (n : ℕ) : Term w d K n →ₗ[K] F.diagram.Vec n :=
  LinearMap.pi fun x =>
    (build (w (x.1.val.headD ⊤) x.2) d).comp
      (LinearMap.pi fun m => LinearMap.proj (⟨x.1,x.2,m⟩ : Token w d n))

def pull (n : ℕ) : F.diagram.Vec n →ₗ[K] Term w d K n :=
  LinearMap.pi fun x => (LinearMap.proj x.2.2).comp
    ((pick (w (x.1.val.headD ⊤) x.2.1) d).comp
      (LinearMap.proj (⟨x.1,x.2.1⟩ : F.diagram.slot n)))

theorem recover (n : ℕ) (x : Term w d K n) :
    F.pull w d n (F.push w d n x) = x := by
  funext e
  rcases e with ⟨l,i,m⟩
  exact congrFun (roundtrip (a := w (l.val.headD ⊤) i) (n := d)
    (fun t => x ⟨l,i,t⟩)) m

theorem pushed (n : ℕ) (x : F.diagram.Vec n) :
    F.push w d n (F.pull w d n x) = F.applyAt F (part w d) x := by
  funext e
  exact truncate (a := w (e.1.val.headD ⊤) e.2) (n := d) (x e)

theorem push_inj (n : ℕ) : Function.Injective (F.push w d n) :=
  Function.LeftInverse.injective (F.recover w d n)

def diff (n : ℕ) : Term w d K n →ₗ[K] Term w d K (n+1) :=
  (F.pull w d (n+1)).comp (((F.diagram.boundary n).restrictScalars K).comp (F.push w d n))

variable (h : F.Graded w)

include h in
theorem lifts (n : ℕ) (x : Term w d K n) :
    F.diagram.boundary n (F.push w d n x) = F.push w d (n+1) (F.diff w d n x) := by
  change _ = F.push w d (n+1) (F.pull w d (n+1) (F.diagram.boundary n (F.push w d n x)))
  rw [F.pushed,← F.chain_map F (F.truncation w d h),← F.pushed,F.recover]

include h in
theorem descends (n : ℕ) (x : F.diagram.Vec n) :
    F.pull w d (n+1) (F.diagram.boundary n x) = F.diff w d n (F.pull w d n x) := by
  apply F.push_inj w d _
  rw [← F.lifts w d h,F.pushed,F.pushed,F.chain_map F (F.truncation w d h)]

def finiteComplex (h : F.Graded w) : Cochains K (Term w d K) where
  d := F.diff w d
  zero := by
    ext x : 1
    apply F.push_inj w d _
    rw [← F.lifts w d h,F.diagram.boundary_start]
    simp
  dd n x := by
    apply F.push_inj w d _
    rw [← F.lifts w d h,← F.lifts w d h,F.diagram.boundary_boundary,map_zero]

def summand (h : F.Graded w) :
    F.diagram.complex.Summand (F.finiteComplex w d h) where
  incl := fun n => F.push w d n
  proj := fun n => F.pull w d n
  recover := F.recover w d
  zero := fun n => map_zero (F.push w d n)
  lift := F.lifts w d h
  descend := F.descends w d h

theorem below (h : F.Graded w) : (F.finiteComplex w d h).Below s :=
  (F.summand w d h).inherit_exactness (fun i hi => F.exact i hi)

end Restrictions.System

end Cumulants

end
end CommutingLifts
