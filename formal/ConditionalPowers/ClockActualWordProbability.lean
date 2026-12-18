import ConditionalPowers.ClockFreshTail
import ConditionalPowers.RealClockStationary
import ConditionalPowers.LongestLetterStop
import Mathlib.Tactic

/-! Exact probabilities of the genuinely selected reversed prefixes. The
strict-before/weak-after source test is not an assumed transport law: it is
equivalent to the shortest-stop parser, including boundary times and empty
words. The conditional probability is the usual i.i.d. cylinder weight. -/
noncomputable section
namespace ConditionalPowers.ClockActualWordProbability
open MeasureTheory Measure Set Finset
open OrdinaryStop ClockComposition ClockFreshTail ProductClockStop ClockPositiveSupport
open RealClockStationary ReverseClockWords LongestLetterStop
open scoped ENNReal
attribute [local instance] Classical.propDecidable

theorem duration_ofFn {A : Type*} (d : A→ℝ) (z : ℕ→A) (n : ℕ) :
    duration d (List.ofFn (fun j : Fin n=>z j))=elapsed d z n := by
  rw [duration,List.map_ofFn,List.sum_ofFn,elapsed]
  exact Fin.sum_univ_eq_sum_range (fun j=>d (z j)) n

theorem sourceTest_ofFn_iff_cut (d : A→ℝ) (hd : ∀ a,0≤d a)
    (r t : ℝ) (N : ℕ) (hN : ∀ z,t-r≤elapsed d z N) (z : ℕ→A) (k : ℕ) :
    sourceTest d t r (List.ofFn (fun j : Fin k=>z j)).reverse ↔
      cutIndex d (t-r) N hN z=k := by
  cases k with
  | zero =>
    simp only [List.ofFn_zero,List.reverse_nil,sourceTest]
    constructor
    · intro h
      exact cut_covered d (sub_nonpos.mpr h) N hN z
    · intro h
      have e := cutIndex_hits d (t-r) N hN z
      rw [h,elapsed,Finset.range_zero,Finset.sum_empty] at e
      exact sub_nonpos.mp e
  | succ k =>
    have H := cut_succ_iff_residual d hd z r t N hN k
    rw [H]
    have e : List.ofFn (fun j : Fin (k+1)=>z j)=
        (List.ofFn (fun j : Fin k=>z j))++[z k] := by
      rw [List.ofFn_succ',List.concat_eq_append]
      rfl
    have eW : duration d (List.ofFn (fun j : Fin k=>z j)).reverse=elapsed d z k := by
      rw [duration,List.map_reverse,(List.reverse_perm _).sum_eq]
      exact duration_ofFn d z k
    rw [e,List.reverse_append,List.reverse_singleton,List.singleton_append,sourceTest,eW]
    have e' : duration d (z k::(List.ofFn (fun j : Fin k=>z j)).reverse)=elapsed d z (k+1) := by
      change d (z k)+duration d (List.ofFn (fun j : Fin k=>z j)).reverse=_
      rw [duration,List.map_reverse,(List.reverse_perm _).sum_eq]
      rw [← duration,duration_ofFn,elapsed_succ]
      ring
    rw [e',elapsed_succ]
    constructor <;> intro h <;> exact ⟨by linarith only [h.1,h.2],by linarith only [h.1,h.2]⟩

theorem inputPrefix_eq_iff {A : Type*} (w : List A) (z : ℕ→A) :
    List.ofFn (fun i : Fin w.length=>z i)=w ↔ ∀ i : Fin w.length,z i=w.get i := by
  constructor
  · intro e i
    have H := congrArg (fun l : List A=>l[i.val]?) e
    have h₀ : i.val<(List.ofFn (fun j : Fin w.length=>z j)).length := by simpa only [List.length_ofFn] using i.isLt
    change (List.ofFn (fun j : Fin w.length=>z j))[i.val]? = w[i.val]? at H
    rw [List.getElem?_eq_getElem h₀,List.getElem?_eq_getElem i.isLt,List.getElem_ofFn] at H
    exact Option.some.inj H
  · intro h
    rw [show (fun i : Fin w.length=>z i)=w.get from funext h,List.ofFn_get]

theorem prefix_eq_at_list_length {A : Type*} (z : ℕ→A) {k : ℕ} {w : List A}
    (h : List.ofFn (fun j : Fin k=>z j)=w) :
    List.ofFn (fun j : Fin w.length=>z j)=w := by
  subst w
  simp only [List.length_ofFn,Fin.val_cast]

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
variable [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]

def inputCylinder (w : ∀ i,List (A i)) : Set (Addr A) :=
  {z | ∀ i (k : Fin (w i).length),z (i,k)=(w i).get k}

theorem inputCylinder_prod
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (w : ∀ i,List (A i)) :
    (infinitePi (fun q : I×ℕ=>p q.1)) (inputCylinder w) =
      ∏ i,((w i).map (fun a=>p i {a})).prod := by
  classical
  let n (i : I) := (w i).length
  let R (q : I×ℕ) : Set (A q.1) :=
    if h : q.2<n q.1 then {(w q.1).get ⟨q.2,h⟩} else Set.univ
  have e : inputCylinder w=(prefixCoords n : Set (I×ℕ)).pi R := by
    ext z
    constructor
    · intro hz q hq
      have h := (prefixCoords_mem n q.1 q.2).mp hq
      change z q∈R q
      simp only [R,dif_pos h,Set.mem_singleton_iff]
      exact hz q.1 ⟨q.2,h⟩
    · intro hz i k
      have hq : (i,(k:ℕ))∈prefixCoords n := (prefixCoords_mem n i k).mpr k.isLt
      have H := hz (i,k) hq
      have he : (k:ℕ)<n i := k.isLt
      simpa only [R,dif_pos he,Set.mem_singleton_iff] using H
  have hR (q : I×ℕ) : MeasurableSet (R q) := by
    unfold R
    split <;> simp
  rw [e,infinitePi_pi _ (fun q _=>hR q)]
  rw [Finset.prod_finset_product (prefixCoords n) Finset.univ (fun i=>Finset.range (n i))
    (fun q=>by rcases q with ⟨i,j⟩; simp only [Finset.mem_univ,true_and,Finset.mem_range,prefixCoords_mem])
    (f:=fun q=>p q.1 (R q))]
  refine Finset.prod_congr rfl (fun i _=>?_ )
  have e' : ∏ k : Fin (n i),p i {(w i).get k} =
      ((w i).map (fun a=>p i {a})).prod := by
    rw [← List.prod_ofFn]
    have eMap := List.map_ofFn (f:= (w i).get) (g:=fun a=>p i {a})
    have eMap' : ((List.ofFn (w i).get).map (fun a=>p i {a}))=
        List.ofFn (fun k : Fin (n i)=>p i {(w i).get k}) := by exact eMap
    rw [← eMap',List.ofFn_get]
  rw [← e',← Fin.prod_univ_eq_prod_range (fun k=>p i (R (i,k))) (n i)]
  exact Finset.prod_congr rfl (fun k _=>by
    have hk : (k:ℕ)<n i := k.isLt
    simp only [R,dif_pos hk]
    exact congrArg (fun v : Fin (w i).length=>p i {(w i).get v}) (Fin.ext rfl))

omit [DecidableEq I] [∀ i,MeasurableSingletonClass (A i)] [∀ i,MeasurableSpace (A i)] in
theorem read_reversed_fibre
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0≤d i a)
    (r : I→ℝ) (t : ℝ) (N : I→ℕ)
    (hN : ∀ i (z : ℕ→A i),t-r i≤elapsed (d i) z (N i))
    (pad : ∀ i,A i) (w : ∀ i,List (A i)) :
    (fun z i=>(decodeWord (readClock d (fun i=>t-r i) N hN pad z i)).reverse) ⁻¹' {w}=
    if ∀ i,sourceTest (d i) t (r i) (w i) then inputCylinder (fun i=>(w i).reverse)
      else ∅ := by
  classical
  ext z
  let k (i : I) := cutIndex (d i) (t-r i) (N i) (hN i) (fun j=>z (i,j))
  let P (i : I) := List.ofFn (fun j : Fin (k i)=>z (i,j))
  let Q (i : I) := (w i).reverse
  have h (i : I) : sourceTest (d i) t (r i) (P i).reverse :=
    (sourceTest_ofFn_iff_cut (d i) (hd i) (r i) t (N i) (hN i) (fun j=>z (i,j)) (k i)).mpr rfl
  change ((fun i=>(decodeWord (readClock d (fun i=>t-r i) N hN pad z i)).reverse)=w) ↔ _
  simp_rw [decode_readClock]
  change ((fun i=>(P i).reverse)=w) ↔ _
  by_cases H : ∀ i,sourceTest (d i) t (r i) (w i)
  · rw [if_pos H]
    constructor
    · intro e i j
      apply (inputPrefix_eq_iff (Q i) (fun k=>z (i,k))).mp
      have hP : P i=Q i := by simpa only [P,Q,List.reverse_reverse] using congrArg List.reverse (congrFun e i)
      exact prefix_eq_at_list_length (k:=k i) (w:=Q i) (fun j=>z (i,j)) hP
    · intro e
      funext i
      have eQ : List.ofFn (fun j : Fin (Q i).length=>z (i,j))=Q i :=
        (inputPrefix_eq_iff (Q i) (fun j=>z (i,j))).mpr (e i)
      have hQ : sourceTest (d i) t (r i) (List.ofFn (fun j : Fin (Q i).length=>z (i,j))).reverse := by
        simpa only [eQ,Q,List.reverse_reverse] using H i
      have hk := (sourceTest_ofFn_iff_cut (d i) (hd i) (r i) t (N i) (hN i)
        (fun j=>z (i,j)) (Q i).length).mp hQ
      have hP : P i=Q i := by simpa only [P,show k i=(Q i).length from hk] using eQ
      simp only [hP,Q,List.reverse_reverse]
  · rw [if_neg H]
    exact ⟨fun e=>(H (fun i=>congrFun e i ▸ h i)).elim,fun h=>h.elim⟩

def branchMass (p : ∀ i,Measure (A i)) (d : ∀ i,A i→ℝ)
    (r : I→ℝ) (t : ℝ) (w : ∀ i,List (A i)) : ℝ≥0∞ :=
  if ∀ i,sourceTest (d i) t (r i) (w i)
  then ∏ i,((w i).map (fun a=>p i {a})).prod
  else 0

theorem read_reversed_fibre_mass
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0≤d i a)
    (r : I→ℝ) (t : ℝ) (N : I→ℕ)
    (hN : ∀ i (z : ℕ→A i),t-r i≤elapsed (d i) z (N i))
    (pad : ∀ i,A i) (w : ∀ i,List (A i)) :
    infinitePi (fun q : I×ℕ=>p q.1)
      ((fun z i=>(decodeWord (readClock d (fun i=>t-r i) N hN pad z i)).reverse) ⁻¹' {w})=
    branchMass p d r t w := by
  rw [read_reversed_fibre d hd r t N hN pad w,branchMass]
  split
  · rw [inputCylinder_prod]
    exact Finset.prod_congr rfl (fun i _=>by rw [List.map_reverse,(List.reverse_perm _).prod_eq])
  · exact measure_empty

#print axioms read_reversed_fibre_mass

#print axioms sourceTest_ofFn_iff_cut
#print axioms inputCylinder_prod
#print axioms read_reversed_fibre
end ConditionalPowers.ClockActualWordProbability
