import ConditionalPowers.OriginalFrostmanFlow
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Function
open scoped ENNReal BigOperators
namespace ConditionalPowers.OriginalFrostmanFront
open OriginalFrostmanFlow
universe u
def Words (A:Type u) :ℕ→Type u
  | 0=> PUnit
  | n+1=>A×Words A n
instance {A:Type*} [Fintype A] (n:ℕ):Fintype (Words A n):=by
  induction n with
  | zero=>exact (inferInstance : Fintype PUnit)
  | succ n ih=>letI:Fintype (Words A n):=ih;exact (inferInstance : Fintype (A×Words A n))
variable {A X:Type*} [Fintype A] [MeasurableSpace X]
def label :(n:ℕ)→Words A n→List A→List A
  | 0,_,w=>w
  | n+1,j,w=>label n j.2 (j.1::w)
theorem split (v:List A→ℝ) (pick:List A→X) (k n:ℕ) (w:List A):
    atoms v pick w (k+n)=∑ j:Words A k,atoms v pick (label k j w) n:=by
  classical
  induction k generalizing w with
  | zero=>simp [Words,label]
  | succ k ih=>
    rw [Nat.succ_add,atoms];simp_rw [ih]
    change _=∑ j:A×Words A k,atoms v pick (label k j.2 (j.1::w)) n
    rw [Fintype.sum_prod_type]
theorem ball (v:List A→ℝ) (nonneg:∀ w,0≤v w) (cut:∀ w,v w≤∑ a:A,v (a::w))
    (S:List A→Set X) (nested:∀ a w,S (a::w)⊆S w) (pick:List A→X) (ok:∀ w,v w≠0 → pick w∈S w)
    (k n:ℕ) (w:List A) (B:Set X) (mb:MeasurableSet B) (J:Finset (Words A k)) (c:ℝ≥0∞)
    (miss:∀ j,j∉J → Disjoint B (S (label k j w)))
    (cap:∀ j∈J,ENNReal.ofReal (v (label k j w))≤c):
    (atoms v pick w (k+n)) B≤(J.card:ℝ≥0∞)*c:=by
  classical
  rw [split v pick k n w,Measure.finset_sum_apply]
  let f:=fun j:Words A k=>(atoms v pick (label k j w) n) B
  have eq:(∑ j:Words A k,f j)=∑ j∈J,f j:=(Finset.sum_subset (Finset.subset_univ J) (fun j _ ne=>away v nonneg cut S nested pick ok _ _ mb (miss j ne))).symm
  change (∑ j:Words A k,f j)≤_;rw [eq]
  calc
    _ ≤ ∑ _j∈J,c:=Finset.sum_le_sum fun j hj=>
      (measure_mono (μ:=atoms v pick (label k j w) n) (subset_univ B)).trans (by rw [total v nonneg cut];exact (ENNReal.ofReal_le_ofReal (bounds v nonneg cut _).2).trans (cap j hj))
    _ = _:=by simp [nsmul_eq_mul]
#print axioms split
#print axioms ball
end ConditionalPowers.OriginalFrostmanFront
