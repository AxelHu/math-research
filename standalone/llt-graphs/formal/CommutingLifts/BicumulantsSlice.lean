module
public import CommutingLifts.BicumulantsGraded

/-!
# Exact summands on finite bidegrees
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Chains Coordinate Matrix Restrictions
namespace Cover

variable {s : ℕ} {I K : Type*} [Fintype I] [Field K] (F : Cover K s I)
variable (A : Scale s) (w : Part s → I → Bi) (d : Bi)

abbrev Token (n : ℕ) :=
  (l : Cell (Part s) n) × (i : I) × A.Mon (w (l.val.headD ⊤) i) d

abbrev Term (K : Type*) (n : ℕ) := Token A w d n → K

def push (n : ℕ) : Term A w d K n →ₗ[K] F.diagram.Vec n :=
  LinearMap.pi fun x =>
    (A.build (w (x.1.val.headD ⊤) x.2) d).comp
      (LinearMap.pi fun m => LinearMap.proj (⟨x.1,x.2,m⟩ : Token A w d n))

def pull (n : ℕ) : F.diagram.Vec n →ₗ[K] Term A w d K n :=
  LinearMap.pi fun x => (LinearMap.proj x.2.2).comp
    ((A.pick (w (x.1.val.headD ⊤) x.2.1) d).comp
      (LinearMap.proj (⟨x.1,x.2.1⟩ : F.diagram.slot n)))

theorem recover (n : ℕ) (x : Term A w d K n) :
    F.pull A w d n (F.push A w d n x) = x := by
  funext e
  rcases e with ⟨l,i,m⟩
  exact congrFun (A.roundtrip (a := w (l.val.headD ⊤) i) (n := d)
    (fun t => x ⟨l,i,t⟩)) m

theorem pushed (n : ℕ) (x : F.diagram.Vec n) :
    F.push A w d n (F.pull A w d n x) = F.applyAt F (part A w d) x := by
  funext e
  rfl

theorem push_inj (n : ℕ) : Function.Injective (F.push A w d n) :=
  Function.LeftInverse.injective (F.recover A w d n)

def diff (n : ℕ) : Term A w d K n →ₗ[K] Term A w d K (n+1) :=
  (F.pull A w d (n+1)).comp (((F.diagram.boundary n).restrictScalars K).comp (F.push A w d n))

variable (h : F.Graded A w)

include h in
theorem lifts (n : ℕ) (x : Term A w d K n) :
    F.diagram.boundary n (F.push A w d n x) = F.push A w d (n+1) (F.diff A w d n x) := by
  change _ = F.push A w d (n+1) (F.pull A w d (n+1) (F.diagram.boundary n (F.push A w d n x)))
  rw [F.pushed,← F.chain_map F (F.truncation A w d h),← F.pushed,F.recover]

include h in
theorem descends (n : ℕ) (x : F.diagram.Vec n) :
    F.pull A w d (n+1) (F.diagram.boundary n x) = F.diff A w d n (F.pull A w d n x) := by
  apply F.push_inj A w d _
  rw [← F.lifts A w d h,F.pushed,F.pushed,F.chain_map F (F.truncation A w d h)]

def finiteComplex (h : F.Graded A w) : Cochains K (Term A w d K) where
  d := F.diff A w d
  zero := by
    ext x : 1
    apply F.push_inj A w d _
    rw [← F.lifts A w d h,F.diagram.boundary_start]
    simp
  dd n x := by
    apply F.push_inj A w d _
    rw [← F.lifts A w d h,← F.lifts A w d h,F.diagram.boundary_boundary,map_zero]

def summand (h : F.Graded A w) :
    F.diagram.complex.Summand (F.finiteComplex A w d h) where
  incl := fun n => F.push A w d n
  proj := fun n => F.pull A w d n
  recover := F.recover A w d
  zero := fun n => map_zero (F.push A w d n)
  lift := F.lifts A w d h
  descend := F.descends A w d h

theorem below (ha : F.Away) (h : F.Graded A w) : (F.finiteComplex A w d h).Below s :=
  (F.summand A w d h).inherit_exactness (fun i hi => F.exact ha i hi)

end Cover

end Bicumulants

end
end CommutingLifts
