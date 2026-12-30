module
public import CommutingLifts.MatroidTestsFunctor
public import CommutingLifts.CumulantsTerms

/-!
# Finite homogeneous summands and the graded comparison
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Coordinate Chains Matrix Degree

namespace Flats

variable {s d : ℕ} {K I : Type*} [Field K] [LinearOrder I] [Fintype I]
    {P Q : Type*} [SemilatticeInf P] [OrderTop P] [SemilatticeInf Q] [OrderTop Q]
    (S : Slice K s d) (A : System K s I)
    (F : Flats s d P) (G : Flats s d Q)

variable (w : Part s → I → ℕ) (j : ℕ)

abbrev Token (n : ℕ) := (l : Cell P n) × (i : I) ×
    Mon (Fin d) (w (F.label (l.val.headD ⊤)) i) j

abbrev Term (K : Type*) (n : ℕ) := F.Token w j n → K

def put (n : ℕ) : F.Term w j K n →ₗ[K] (F.diagram S A).Vec n :=
  LinearMap.pi fun x =>
    (build (w (F.label (x.1.val.headD ⊤)) x.2) j).comp
      (LinearMap.pi fun m => LinearMap.proj (⟨x.1,x.2,m⟩ : F.Token w j n))

def get (n : ℕ) : (F.diagram S A).Vec n →ₗ[K] F.Term w j K n :=
  LinearMap.pi fun x => (LinearMap.proj x.2.2).comp
    ((pick (w (F.label (x.1.val.headD ⊤)) x.2.1) j).comp
      (LinearMap.proj (⟨x.1,x.2.1⟩ : (F.diagram S A).slot n)))

theorem recover (n : ℕ) (v : F.Term w j K n) :
    F.get S A w j n (F.put S A w j n v) = v := by
  funext e
  rcases e with ⟨l,i,m⟩
  exact congrFun (roundtrip (a := w (F.label (l.val.headD ⊤)) i) (n := j)
    (fun t => v ⟨l,i,t⟩)) m

theorem truncateAt (n : ℕ) (v : (F.diagram S A).Vec n) :
    F.put S A w j n (F.get S A w j n v) = F.applyAt S A A (cut d K w j) v := by
  funext e
  exact truncate (a := w (F.label (e.1.val.headD ⊤)) e.2) (n := j) (v e)

theorem put_inj (n : ℕ) : Function.Injective (F.put S A w j n) :=
  Function.LeftInverse.injective (F.recover S A w j n)

def diff (n : ℕ) : F.Term w j K n →ₗ[K] F.Term w j K (n+1) :=
  (F.get S A w j (n+1)).comp
    ((((F.diagram S A).boundary n).restrictScalars K).comp (F.put S A w j n))

def transfer (n : ℕ) : G.Term w j K n →ₗ[K] F.Term w j K n :=
  (F.get S A w j n).comp (((F.pull S A G n).restrictScalars K).comp (G.put S A w j n))

variable (hw : A.Graded w)

include hw in
theorem lifts (n : ℕ) (v : F.Term w j K n) :
    (F.diagram S A).boundary n (F.put S A w j n v) =
      F.put S A w j (n+1) (F.diff S A w j n v) := by
  change _ = F.put S A w j (n+1) (F.get S A w j (n+1)
    ((F.diagram S A).boundary n (F.put S A w j n v)))
  rw [F.truncateAt, ← F.apply_boundary S A A (preserves S A w hw j),
    ← F.truncateAt, F.recover]

include hw in
theorem descends (n : ℕ) (v : (F.diagram S A).Vec n) :
    F.get S A w j (n+1) ((F.diagram S A).boundary n v) =
      F.diff S A w j n (F.get S A w j n v) := by
  apply F.put_inj S A w j
  rw [← F.lifts S A w j hw, F.truncateAt, F.truncateAt,
    F.apply_boundary S A A (preserves S A w hw j)]

include hw in
theorem put_transfer (n : ℕ) (v : G.Term w j K n) :
    F.put S A w j n (F.transfer S A G w j n v) =
      F.pull S A G n (G.put S A w j n v) := by
  change F.put S A w j n (F.get S A w j n (F.pull S A G n (G.put S A w j n v))) = _
  rw [F.truncateAt, F.apply_pull S A A G (preserves S A w hw j), ← G.truncateAt, G.recover]

def finiteComplex (hw : A.Graded w) : Cochains K (F.Term w j K) where
  d := F.diff S A w j
  zero := by
    ext x : 1
    apply F.put_inj S A w j
    rw [← F.lifts S A w j hw, (F.diagram S A).boundary_start]
    simp
  dd n x := by
    apply F.put_inj S A w j
    rw [← F.lifts S A w j hw, ← F.lifts S A w j hw,
      (F.diagram S A).boundary_boundary, map_zero]

def summand (hw : A.Graded w) :
    (F.diagram S A).complex.Summand (F.finiteComplex S A w j hw) where
  incl := fun n => F.put S A w j n
  proj := fun n => F.get S A w j n
  recover := F.recover S A w j
  zero := fun n => map_zero (F.put S A w j n)
  lift := F.lifts S A w j hw
  descend := F.descends S A w j hw

end Flats

end MatroidTests

end
end CommutingLifts
