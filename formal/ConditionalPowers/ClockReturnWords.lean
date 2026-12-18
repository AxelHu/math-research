import ConditionalPowers.CompactClockRecurrence
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic

/-! Word construction for the genuine product clock. Each arm
concatenates a block for every chosen letter, in its own fixed
order; the resulting normalized delay and rotation approach the
identity together. The groups need not be commutative. -/
noncomputable section
namespace ConditionalPowers.ClockReturnWords
open Filter Set Finset Topology

variable {I : Type*} [Fintype I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
variable [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)]
variable [∀ i,IsTopologicalGroup (G i)] [∀ i,CompactSpace (G i)] [∀ i,FirstCountableTopology (G i)]

def wordDelay (d : ∀ i,A i→ℝ) (i : I) (w : List (A i)) : ℝ :=
  (w.map (d i)).sum

def wordRotation (U : ∀ i,A i→G i) (i : I) (w : List (A i)) : G i :=
  (w.map (U i)).prod

omit [Fintype I] [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] [∀ i,TopologicalSpace (G i)]
    [∀ i,IsTopologicalGroup (G i)] [∀ i,CompactSpace (G i)] [∀ i,FirstCountableTopology (G i)] in
theorem wordRotation_append (U : ∀ i,A i→G i) (i : I) (v w : List (A i)) :
    wordRotation U i (v++w)=wordRotation U i v*wordRotation U i w := by
  simp only [wordRotation,List.map_append,List.prod_append]

omit [Fintype I] [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] [∀ i,TopologicalSpace (G i)]
    [∀ i,IsTopologicalGroup (G i)] [∀ i,CompactSpace (G i)] [∀ i,FirstCountableTopology (G i)] in
theorem block_rotation (U : ∀ i,A i→G i) (i : I) (l : List (A i)) (m : A i→ℕ) :
    wordRotation U i (l.flatMap fun a=>List.replicate (m a) a)=
      (l.map fun a=>U i a ^ m a).prod := by
  induction l with
  | nil => rfl

  | cons a l ih =>
    rw [List.flatMap_cons,wordRotation_append,ih]
    simp only [wordRotation,List.map_replicate,List.prod_replicate,List.map_cons,List.prod_cons]

omit [Fintype I] [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] [∀ i,Group (G i)]
    [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)] [∀ i,CompactSpace (G i)]
    [∀ i,FirstCountableTopology (G i)] in
theorem block_delay (d : ∀ i,A i→ℝ) (i : I) (l : List (A i)) (m : A i→ℕ) :
    wordDelay d i (l.flatMap fun a=>List.replicate (m a) a)=
      (l.map fun a=>(m a:ℝ)*d i a).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons,wordDelay,List.map_append,List.sum_append] at ⊢
    simp only [List.map_replicate,List.sum_replicate,nsmul_eq_mul,List.map_cons,List.sum_cons]
    dsimp only [wordDelay] at ih
    rw [ih]

omit [Fintype I] [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] [∀ i,CompactSpace (G i)]
    [∀ i,FirstCountableTopology (G i)] in
theorem continuous_block_product (i : I) (l : List (A i)) :
    Continuous (fun x : A i→G i=>(l.map x).prod) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    simpa only [List.map_cons,List.prod_cons] using (continuous_apply a).mul ih

omit [Fintype I] [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] [∀ i,Group (G i)]
    [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)] [∀ i,CompactSpace (G i)]
    [∀ i,FirstCountableTopology (G i)] in
theorem block_count_ge [∀ i,DecidableEq (A i)] (i : I) (l : List (A i))
    (m : A i→ℕ) {a : A i} (ha : a∈l) :
    m a≤(l.flatMap fun b=>List.replicate (m b) b).count a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.flatMap_cons,List.count_append]
    rcases List.mem_cons.mp ha with h|h
    · subst b
      simp only [List.count_replicate_self]
      exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem arbitrarily_late_return_blocks [∀ i,DecidableEq (A i)] (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a)
    (U : ∀ i,A i→G i) (l : ∀ i,List (A i))
    (hcover : ∀ i a,a∈l i) (hnd : ∀ i,(l i).Nodup)
    (N : ℕ) {ε : ℝ} (hε : 0<ε)
    (V : ∀ i,Set (G i)) (hV : ∀ i,V i∈𝓝 1) :
    ∃ t : ℕ,N≤t ∧ ∃ m : ∀ i,A i→ℕ, (∀ i a,N≤m i a) ∧
      ∀ i, let w := (l i).flatMap fun a=>List.replicate (m i a) a
      |wordDelay d i w-(t:ℝ)|<ε ∧ wordRotation U i w∈V i ∧
      ∀ a,N≤w.count a := by
  let κ (i : I) : ℝ := Fintype.card (A i)
  have hκ (i : I) : 0<κ i := by
    change (0:ℝ)<(Fintype.card (A i):ℝ)
    exact_mod_cast (Fintype.card_pos (α:=A i))
  let c (j : Σ i,A i) : ℝ := (κ j.1*d j.1 j.2)⁻¹
  have hc (j : Σ i,A i) : 0<c j := inv_pos.mpr (mul_pos (hκ _) (hd _ _))
  let W (i : I) : Set (A i→G i) := (fun x=>(List.map x (l i)).prod) ⁻¹' V i
  have hW (i : I) : W i∈𝓝 (fun _=>1 : A i→G i) := by
    have H := ((continuous_block_product (G:=G) i (l i)).continuousAt
      (x:=fun _ : A i=>(1:G i))).tendsto
    apply H
    simpa only [List.prod_map_one] using hV i
  have hBxs (i : I) : ∃ J : Set (A i),∃ B : A i→Set (G i),
      (∀ a,B a∈𝓝 1) ∧ J.pi B ⊆ W i := by
    have H := hW i
    rw [nhds_pi] at H
    obtain ⟨J,_,B,hB,hW⟩ := Filter.mem_pi.mp H
    exact ⟨J,B,hB,hW⟩
  choose J W' hW' hWV using hBxs
  let B : ℝ := ∑ j : Σ i,A i, d j.1 j.2
  have hB : 0≤B := Finset.sum_nonneg fun j _=>(hd j.1 j.2).le
  let δ : ℝ := ε/(B+1)
  have hδ : 0<δ := div_pos hε (by linarith only [hB])
  obtain ⟨t,ht,m,hm⟩ := CompactClockRecurrence.compact_clock_recurrence
    (G:=fun j : Σ i,A i=>G j.1) c hc (fun j=>U j.1 j.2) N hδ
    (fun j=>(W' j.1) j.2) (fun j=>hW' j.1 j.2)
  let w (i : I) : List (A i) := (l i).flatMap fun a=>List.replicate (m ⟨i,a⟩) a
  refine ⟨t,ht,fun i a=>m ⟨i,a⟩,fun i a=>(hm ⟨i,a⟩).1,fun i=>⟨?_ ,?_ ,?_⟩⟩
  · change |wordDelay d i (w i)-(t:ℝ)|<ε
    -- Compare the sum of all rounded durations with the common clock.
    have hSet : (l i).toFinset = Finset.univ := by
      ext a
      simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
      exact hcover i a
    have hsum (F : A i→ℝ) : ((l i).map F).sum = ∑ a,F a := by
      have H : ∑ a∈(l i).toFinset,F a = ((l i).map F).sum := by
        exact List.sum_toFinset _ (hnd i)
      rw [hSet] at H
      exact H.symm
    have htime : ∑ a : A i,(t:ℝ)*c ⟨i,a⟩*d i a=(t:ℝ) := by
      have H (a : A i) : (t:ℝ)*c ⟨i,a⟩*d i a=(t:ℝ)/κ i := by
        dsimp only [c]
        field_simp [(hκ i).ne',(hd i a).ne']
      simp_rw [H]
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change κ i*((t:ℝ)/κ i)=(t:ℝ)
      field_simp [(hκ i).ne']
    calc
      |wordDelay d i (w i)-(t:ℝ)| =
          |∑ a : A i,((m ⟨i,a⟩:ℝ)-(t:ℝ)*c ⟨i,a⟩)*d i a| := by
        dsimp only [w]
        rw [block_delay,hsum]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib,htime]
      _ ≤ ∑ a : A i,|((m ⟨i,a⟩:ℝ)-(t:ℝ)*c ⟨i,a⟩)*d i a| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : A i,δ*d i a := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul,abs_of_pos (hd i a)]
        exact mul_le_mul_of_nonneg_right (hm ⟨i,a⟩).2.1.le (hd i a).le
      _ = δ*(∑ a : A i,d i a) := (Finset.mul_sum _ _ _).symm
      _ ≤ δ*B := by
        apply mul_le_mul_of_nonneg_left _ hδ.le
        change (∑ a : A i,d i a)≤(∑ j : Σ k,A k,d j.1 j.2)
        rw [Fintype.sum_sigma]
        change (∑ a : A i,d i a)≤∑ k : I,∑ a : A k,d k a
        exact Finset.single_le_sum (f:=fun j : I=>∑ a : A j,d j a)
          (fun j _=>Finset.sum_nonneg (fun a _=>(hd j a).le)) (Finset.mem_univ i)
      _ < ε := by
        have H : δ*(B+1)=ε := div_mul_cancel₀ _ (by linarith only [hB])
        nlinarith only [H,hδ]
  · change wordRotation U i (w i)∈V i
    dsimp only [w]
    rw [block_rotation]
    exact hWV i (fun a _=>(hm ⟨i,a⟩).2.2)
  · intro a
    change N≤(w i).count a
    dsimp only [w]
    exact (hm ⟨i,a⟩).1.trans (block_count_ge i (l i) (fun b=>m ⟨i,b⟩) (hcover i a))


theorem arbitrarily_late_return_words [∀ i,DecidableEq (A i)] (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a)
    (U : ∀ i,A i→G i) (l : ∀ i,List (A i))
    (hcover : ∀ i a,a∈l i) (hnd : ∀ i,(l i).Nodup)
    (N : ℕ) {ε : ℝ} (hε : 0<ε)
    (V : ∀ i,Set (G i)) (hV : ∀ i,V i∈𝓝 1) :
    ∃ t : ℕ,N≤t ∧ ∃ w : ∀ i,List (A i),∀ i,
      |wordDelay d i (w i)-(t:ℝ)|<ε ∧ wordRotation U i (w i)∈V i ∧
      ∀ a,N≤(w i).count a := by
  obtain ⟨t,ht,m,_,hm⟩ := arbitrarily_late_return_blocks d hd U l hcover hnd N hε V hV
  exact ⟨t,ht,fun i=>(l i).flatMap fun a=>List.replicate (m i a) a,hm⟩

#print axioms arbitrarily_late_return_blocks

#print axioms block_rotation
#print axioms block_delay
#print axioms arbitrarily_late_return_words
end ConditionalPowers.ClockReturnWords
