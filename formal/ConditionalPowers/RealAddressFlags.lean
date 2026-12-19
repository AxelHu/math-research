import ConditionalPowers.RealEntropyRestricted
import Mathlib.Tactic
noncomputable section
open MeasureTheory
namespace ConditionalPowers.RealAddressFlags
open RealStopTree RealPathWeights VaryingLabelCap
variable {X : Type*} [MeasurableSpace X] {V : ℕ→Type*}
  [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]

/-- Follow the actual address to its positive terminal prefix. Every
earlier ancestor on this path has positive mass, even if the particular
infinite address chosen for the ball test has probability zero. -/
theorem flags (μ : Measure X) [IsFiniteMeasure μ] (W : ∀ n,X→V n)
    (hw : ∀ n,Measurable (W n)) (par : ∀ n,V (n+1)→V n) (href : ∀ n x,par n (W (n+1) x)=W n x)
    (allow : ∀ n,Live μ W n→Live μ W (n+1)→Bool) (N : ℕ) (x : X)
    (edge : ∀ n<N,∀ (i:Live μ W n) (j:Live μ W (n+1)),W n x=i.val → W (n+1) x=j.val → allow n i j=true)
    (j : Live μ W N) (hj : W N x=j.val) : flag (parent μ W hw par href) allow N j=true := by
  induction N with
  | zero => rfl
  | succ n ih =>
    let i := parent μ W hw par href n j
    have hi : W n x=i.val := (href n x).symm.trans (congrArg (par n) hj)
    change (flag _ allow n i && allow n i j)=true
    simp only [ih (fun k hk=>edge k (by omega)) i hi,edge n (by omega) i j hi hj,Bool.and_self]
#print axioms flags
end ConditionalPowers.RealAddressFlags
