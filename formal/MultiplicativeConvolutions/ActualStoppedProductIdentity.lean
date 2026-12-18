import MultiplicativeConvolutions.ProductCutRefinement
import MultiplicativeConvolutions.ActualClockRescaling
import MultiplicativeConvolutions.CodedCylinderDiameters

/-! On every genuine product stopped cell, the coded vector is exactly
the cell's center plus a common clock scale times a signed diagonal
applied to the centered fresh tails. All coefficients are determined
by the prefix, and the center stays in the original product. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualStoppedProductIdentity
open Set Finset
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.ProductCutRefinement
open MultiplicativeConvolutions.CodedCylinderDiameters
open MultiplicativeConvolutions.CodedPolynomialExclusions

variable {I : Type*} [Fintype I] {m : ℕ} [NeZero m]

def rawCode (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m) (x : I→ℕ→Fin m) (i : I) :=
  (S i).code (x i)

theorem actual_product_cell_identity
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m)
    (b s : I→Fin m→ℝ) (h : ∀ i j z,((S i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0 < |s i j|) {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB0 : 0<B) (hB : ∀ i j,clockDuration (s i) j≤B)
    {t : ℝ} (ht : 0≤t) {K : I→ℕ} {w : JointKey m K}
    (hw : w∈jointGoodKeys (fun i=>clockDuration (s i)) ha hA t K) :
    ∃ z v : I→ℝ,z∈Set.univ.pi E ∧ (∀ i,Real.exp (-B)≤|v i| ∧ |v i|≤1) ∧
      ∀ x∈jointStopCell w,rawCode E S x=z+(fun i=>Real.exp (-t)*v i*(jointCode E S (jointKeyTail w x) i)) := by
  let z (i : I) := wordMap (S i).S (w i).1.1 (extend (w i)) (S i).center
  let v (i : I) := Real.exp t*prefixSlope (s i) (extend (w i)) (w i).1.1
  have hwᵢ (i : I) : w i∈goodKeys (clockDuration (s i)) ha (hA i) t (K i) :=
    (Finset.mem_filter.mp hw).2 i
  have hCut (i : I) : firstCut (clockDuration (s i)) ha (hA i) (extend (w i)) t=(w i).1.1 :=
    (Finset.mem_filter.mp (hwᵢ i)).2
  have hv (i : I) : Real.exp (-B)≤|v i| ∧ |v i|≤1 := by
    have H := actual_stopped_clock_identity (S i) (b i) (s i) (h i) (hs i)
      ha (hA i) hB0 (hB i) (extend (w i)) ht
    simp only [hCut] at H
    exact ⟨H.2.1,H.2.2.1⟩
  refine ⟨z,v,fun i _=>prefix_stays _ _ _ (S i).center_mem,hv,fun x hx=>?_⟩
  funext i
  have hC := cell_cut_eq (clockDuration (s i)) ha (hA i) (hwᵢ i) (hx i (Set.mem_univ i))
  have H := actual_stopped_clock_identity (S i) (b i) (s i) (h i) (hs i)
    ha (hA i) hB0 (hB i) (x i) ht
  simp only [hC] at H
  have hAg : ∀ j<(w i).1.1,x i j=extend (w i) j := by
    intro j hj
    rw [extend,dif_pos hj]
    exact (mem_cell_iff _ _).mp (hx i (Set.mem_univ i)) ⟨j,hj⟩
  have hSlope : prefixSlope (s i) (x i) (w i).1.1=prefixSlope (s i) (extend (w i)) (w i).1.1 :=
    Finset.prod_congr rfl fun j hj=>congrArg (s i) (hAg _ (Finset.mem_range.mp hj))
  change (S i).code (x i)=z i+Real.exp (-t)*v i*
    ((S i).code (fun j=>x i ((w i).1.1+j))-(S i).center)
  dsimp [z,v]
  rw [←hSlope,←wordMap_same_prefix (S i) _ hAg]
  exact H.2.2.2

end MultiplicativeConvolutions.ActualStoppedProductIdentity
