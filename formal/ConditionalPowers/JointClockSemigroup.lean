import ConditionalPowers.ClockReturnWords
import ConditionalPowers.PositiveClockDensity
import Mathlib.Tactic

/-! Clock-return words in their actual product group. A common time
translation subtracts the same delay on every arm. -/
noncomputable section
namespace ConditionalPowers.JointClockSemigroup
open Filter Set Topology ClockReturnWords PositiveClockDensity Multiplicative

variable {I : Type*} {A G : I→Type*}
abbrev Joint (G : I→Type*) := ∀ i, Multiplicative ℝ × G i

variable [∀ i,Group (G i)]

def element (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (t : ℝ) (w : ∀ i,List (A i)) :
    Joint G :=
  fun i=>(ofAdd (wordDelay d i (w i)-t),wordRotation U i (w i))

theorem element_zero_empty (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) :
    element d U 0 (fun _=>[])=(1:Joint G) := by
  funext i
  apply Prod.ext
  · change (0:ℝ)-0=0
    simp only [sub_zero]
  · rfl

theorem element_mul (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (s t : ℝ)
    (u v : ∀ i,List (A i)) :
    element d U s u*element d U t v=element d U (s+t) (fun i=>u i++v i) := by
  funext i
  apply Prod.ext
  · change wordDelay d i (u i)-s+(wordDelay d i (v i)-t)=wordDelay d i (u i++v i)-(s+t)
    simp only [wordDelay,List.map_append,List.sum_append]
    ring
  · exact (wordRotation_append U i (u i) (v i)).symm

def deepWords [∀ i,DecidableEq (A i)] (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (N : ℕ) : Set (Joint G) :=
  {x | ∃ t : ℝ, (N:ℝ)≤t ∧ ∃ w : ∀ i,List (A i), (∀ i a,N≤(w i).count a) ∧
    element d U t w=x}

theorem concat_deepWords [∀ i,DecidableEq (A i)] (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (N : ℕ) (x y : Joint G)
    (hx : x∈deepWords d U 0) (hy : y∈deepWords d U N) : x*y∈deepWords d U N := by
  obtain ⟨s,hs,u,_,rfl⟩ := hx
  obtain ⟨t,ht,v,hv,rfl⟩ := hy
  rw [Nat.cast_zero] at hs
  refine ⟨s+t,by linarith only [hs,ht],fun i=>u i++v i,?_ ,?_⟩
  · intro i a
    rw [List.count_append]
    exact (hv i a).trans (Nat.le_add_left _ _)
  · exact (element_mul d U s t u v).symm

theorem deepWords_antitone [∀ i,DecidableEq (A i)] (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) :
    Antitone (deepWords d U) := by
  intro n m hnm x hx
  obtain ⟨t,ht,w,hw,rfl⟩ := hx
  exact ⟨t,(by exact_mod_cast hnm : (n:ℝ)≤m).trans ht,w,fun i a=>hnm.trans (hw i a),rfl⟩

section Topology

variable [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)]

theorem left_mul_preserves_deepWords [∀ i,DecidableEq (A i)]
    (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) {x y : Joint G}
    (hx : x∈deepWords d U 0) (hy : y∈deep (deepWords d U)) :
    x*y∈deep (deepWords d U) :=
  left_mul_deep (concat_deepWords d U) hx hy

omit [∀ i,IsTopologicalGroup (G i)] in
theorem one_neighborhood_box [Fintype I] {V : Set (Joint G)} (hV : V∈𝓝 1) :
    ∃ ε>0, ∃ W : ∀ i,Set (G i), (∀ i,W i∈𝓝 1) ∧
      ∀ C : Joint G, (∀ i, |toAdd (C i).1|<ε ∧ (C i).2∈W i) → C∈V := by
  classical
  rw [nhds_pi] at hV
  obtain ⟨J,_,S,hS,hJV⟩ := Filter.mem_pi.mp hV
  have hBox (i : I) : ∃ δ>0,∃ W : Set (G i),W∈𝓝 1 ∧
      ∀ (x : ℝ) (g : G i),|x|<δ → g∈W → (ofAdd x,g)∈S i := by
    have H : S i∈𝓝 ((1:Multiplicative ℝ),(1:G i)) := hS i
    rw [nhds_prod_eq] at H
    obtain ⟨V',hV',W,hW,hsub⟩ := Filter.mem_prod_iff.mp H
    have hVR : (ofAdd : ℝ→Multiplicative ℝ) ⁻¹' V' ∈ 𝓝 (0:ℝ) :=
      continuous_ofAdd.continuousAt.tendsto hV'
    obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp hVR
    refine ⟨δ,hδ,W,hW,fun x g hx hg=>hsub ⟨?_ ,hg⟩⟩
    apply hδV
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hx
  choose δ hδ W hW hSW using hBox
  let B : Finset ℝ := insert 1 (Finset.univ.image δ)
  have hB : B.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let ε := B.min' hB
  have hE : 0<ε := by
    have hm : ε∈B := B.min'_mem hB
    rcases Finset.mem_insert.mp hm with he|hm
    · rw [he]
      exact zero_lt_one
    · obtain ⟨i,_,he⟩ := Finset.mem_image.mp hm
      rw [←he]
      exact hδ i
  refine ⟨ε,hE,W,hW,fun C hC=>hJV ?_⟩
  intro i _
  have hle : ε≤δ i := B.min'_le _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  exact hSW i _ _ ((hC i).1.trans_le hle) (hC i).2

theorem identity_mem_deep [Fintype I] [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
    [∀ i,DecidableEq (A i)] [∀ i,CompactSpace (G i)] [∀ i,FirstCountableTopology (G i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,A i→G i) :
    (1:Joint G)∈deep (deepWords d U) := by
  apply deep_mem.mpr
  intro n
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨ε,hε,W,hW,hWV⟩ := one_neighborhood_box hV
  let l (i : I) : List (A i) := (Finset.univ : Finset (A i)).toList
  have hc (i : I) (a : A i) : a∈l i := by simp [l]
  have hn (i : I) : (l i).Nodup := Finset.nodup_toList _
  obtain ⟨t,ht,w,hw⟩ := arbitrarily_late_return_words d hd U l hc hn n hε W hW
  refine ⟨element d U t w,hWV _ ?_,⟨t,by exact_mod_cast ht,w,fun i=>(hw i).2.2,rfl⟩⟩
  intro i
  exact ⟨(hw i).1,(hw i).2.1⟩


def commonShift (t : ℝ) : Joint G := fun _=>(ofAdd (-t),1)

omit [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)] in
theorem element_empty_eq_shift (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (s : ℝ) :
    element d U s (fun _=>[])=commonShift s := by
  funext i
  apply Prod.ext
  · change (0:ℝ)-s = -s
    exact zero_sub s
  · rfl

omit [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)] in
theorem commonShift_inv (s : ℝ) : (commonShift (G:=G) s)⁻¹=commonShift (-s) := by
  funext i
  exact Prod.ext rfl (inv_one)

theorem commonShift_deep [∀ i,DecidableEq (A i)]
    (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (h1 : (1:Joint G)∈deep (deepWords d U)) (s : ℝ) :
    commonShift s∈deep (deepWords d U) := by
  apply deep_mem.mpr
  intro n
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨M,hM⟩ := exists_nat_ge ((n:ℝ)-s)
  have hV' : (fun x : Joint G=>commonShift s*x) ⁻¹' V ∈ 𝓝 1 := by
    have H := (continuous_const.mul continuous_id :
      Continuous (fun x : Joint G=>commonShift s*x)).continuousAt (x:=1)
    exact H.tendsto (show V∈𝓝 (commonShift s*1) by rwa [mul_one])
  obtain ⟨x,hxV,hx⟩ := mem_closure_iff_nhds.mp (deep_mem.mp h1 (max n M)) _ hV'
  obtain ⟨t,ht,w,hw,rfl⟩ := hx
  refine ⟨commonShift s*element d U t w,hxV,?_⟩
  have H₁ : (M:ℝ)≤(max n M:ℕ) := by exact_mod_cast (le_max_right n M)
  refine ⟨s+t,by linarith only [H₁,ht,hM],w,fun i a=>(le_max_left n M).trans (hw i a),?_⟩
  rw [←element_empty_eq_shift d U,element_mul]
  congr 1

section Single

variable [DecidableEq I] [∀ i,DecidableEq (A i)]

def single (j : I) (a : A j) (i : I) : List (A i) :=
  if h : j=i then [h ▸ a] else []

omit [∀ i,DecidableEq (A i)] in
theorem single_self (j : I) (a : A j) : single j a j=[a] := by simp [single]

omit [∀ i,DecidableEq (A i)] in
theorem single_other {j i : I} (a : A j) (h : j≠i) : single j a i=[] := by
  simp only [single,dif_neg h]

omit [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)] in
theorem letter_mem_zero (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (j : I) (a : A j) :
    element d U 0 (single j a)∈deepWords d U 0 := by
  exact ⟨0,by simp only [Nat.cast_zero,le_refl],single j a,fun _ _=>Nat.zero_le _,rfl⟩

theorem letter_deep (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (h1 : (1:Joint G)∈deep (deepWords d U)) (j : I) (a : A j) :
    element d U 0 (single j a)∈deep (deepWords d U) := by
  simpa only [mul_one] using left_mul_preserves_deepWords d U (letter_mem_zero d U j a) h1


theorem singleton_suffix_return [Fintype I] [∀ i,Fintype (A i)]
    [∀ i,Nonempty (A i)] [∀ i,CompactSpace (G i)] [∀ i,FirstCountableTopology (G i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,A i→G i)
    (j : I) (a : A j) (n : ℕ) :
    (1:Joint G)∈closure ((fun z=>z*element d U 0 (single j a)) '' deepWords d U n) := by
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨ε,hε,W,hW,hWV⟩ := one_neighborhood_box hV
  let L : List (A j) := ((Finset.univ : Finset (A j)).erase a).toList
  have hL : a∉L := by simp [L]
  let l (i : I) : List (A i) := by
    by_cases h : i=j
    · subst i
      exact L++[a]
    · exact (Finset.univ : Finset (A i)).toList
  have hlj : l j=L++[a] := by simp [l]
  have hli (i : I) (hi : i≠j) : l i=(Finset.univ : Finset (A i)).toList := by
    simp [l,hi]
  have hcover (i : I) (b : A i) : b∈l i := by
    by_cases hi : i=j
    · subst i
      rw [hlj]
      simp only [L,List.mem_append,Finset.mem_toList,Finset.mem_erase,Finset.mem_univ,
        and_true,List.mem_singleton]
      exact (em _).symm
    · simp only [hli i hi,Finset.mem_toList,Finset.mem_univ]
  have hnd (i : I) : (l i).Nodup := by
    by_cases hi : i=j
    · subst i
      rw [hlj]
      apply List.nodup_append'.mpr
      exact ⟨Finset.nodup_toList _,List.nodup_singleton _,by
        intro b hb hc
        have e : b=a := List.mem_singleton.mp hc
        exact hL (e ▸ hb)⟩
    · rw [hli i hi]
      exact Finset.nodup_toList _
  obtain ⟨t,ht,m,hm,h⟩ := arbitrarily_late_return_blocks d hd U l hcover hnd (n+1) hε W hW
  let w (i : I) : List (A i) := (l i).flatMap fun b=>List.replicate (m i b) b
  let P := (L.flatMap fun b=>List.replicate (m j b) b)++List.replicate (m j a-1) a
  have hpos : 0<m j a := (Nat.zero_lt_succ n).trans_le (hm j a)
  have he : w j=P++[a] := by
    dsimp only [w,P]
    rw [hlj,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.append_assoc]
    congr 1
    conv_lhs => rw [show m j a = (m j a-1)+1 by omega, List.replicate_succ']
  let p (i : I) : List (A i) := by
    by_cases hi : i=j
    · subst i
      exact P
    · exact w i
  have hp (i : I) : w i=p i++single j a i := by
    by_cases hi : i=j
    · subst i
      simpa only [p,dif_pos rfl,single_self] using he
    · simp only [p,dif_neg hi,single_other a (Ne.symm hi),List.append_nil]
  have hpN (i : I) (b : A i) : n≤(p i).count b := by
    have H : n+1≤(w i).count b := (h i).2.2 b
    rw [hp i,List.count_append] at H
    have hlen : (single j a i).length≤1 := by
      by_cases hi : i=j
      · subst i
        simp only [single_self,List.length_singleton,le_refl]
      · simp only [single_other a (Ne.symm hi),List.length_nil,Nat.zero_le]
    have hle : (single j a i).count b≤1 := (List.count_le_length).trans hlen
    omega
  refine ⟨element d U t w,hWV _ (fun i=>⟨(h i).1,(h i).2.1⟩),?_⟩
  refine ⟨element d U t p,⟨t,by exact_mod_cast (Nat.le_succ n).trans ht,p,hpN,rfl⟩,?_⟩
  change element d U t p * element d U 0 (single j a)=element d U t w
  rw [element_mul,add_zero]
  congr 1
  funext i
  exact (hp i).symm

theorem actual_letter_inverse_deep [Fintype I] [∀ i,Fintype (A i)]
    [∀ i,Nonempty (A i)] [∀ i,CompactSpace (G i)] [∀ i,FirstCountableTopology (G i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,A i→G i) (j : I) (a : A j) :
    (element d U 0 (single j a))⁻¹∈deep (deepWords d U) :=
  inverse_deep_of_returns (singleton_suffix_return d hd U j a)

def generators (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) : Set (Joint G) :=
  range (commonShift (G:=G)) ∪ range (fun a : Σ i,A i=>element d U 0 (single a.1 a.2))

/-- Every element of the concrete closed joint clock group is
approximated by actual positive words with arbitrarily large
normalizing time and all letter counts arbitrarily large. -/
theorem actual_generated_group_density [Fintype I] [∀ i,Fintype (A i)]
    [∀ i,Nonempty (A i)] [∀ i,CompactSpace (G i)] [∀ i,FirstCountableTopology (G i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,A i→G i)
    {x : Joint G} (hx : x∈(Subgroup.closure (generators d U)).topologicalClosure)
    (n : ℕ) {V : Set (Joint G)} (hV : V∈𝓝 x) :
    ∃ t : ℝ, (n:ℝ)≤t ∧ ∃ w : ∀ i,List (A i), (∀ i a,n≤(w i).count a) ∧
      element d U t w∈V := by
  have h1 := identity_mem_deep d hd U
  have hG : ∀ a∈generators d U,a∈deep (deepWords d U) ∧ a⁻¹∈deep (deepWords d U) := by
    intro y hy
    rcases hy with ⟨s,rfl⟩|⟨⟨j,a⟩,rfl⟩
    · exact ⟨commonShift_deep d U h1 s,by
        rw [commonShift_inv]
        exact commonShift_deep d U h1 (-s)⟩
    · exact ⟨letter_deep d U h1 j a,actual_letter_inverse_deep d hd U j a⟩
  obtain ⟨_,⟨t,ht,w,hw,rfl⟩,hy⟩ := open_hits_deep_words (concat_deepWords d U) h1 hG hx n hV
  exact ⟨t,ht,w,hw,hy⟩


omit [∀ i,DecidableEq (A i)] [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)] in
theorem tuple_letter_mem [Fintype I]
    (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (a : ∀ i,A i) :
    element d U 0 (fun i=>[a i])∈Subgroup.closure (generators d U) := by
  let F (l : Finset I) (i : I) : List (A i) := if i∈l then [a i] else []
  have H (l : Finset I) : element d U 0 (F l)∈Subgroup.closure (generators d U) := by
    induction l using Finset.induction_on with
    | empty =>
      have e : F ∅=fun _=>[] := by funext k; simp [F]
      rw [e,element_zero_empty]
      exact Subgroup.one_mem _
    | @insert j l hj ih =>
      have gen : element d U 0 (single j (a j))∈Subgroup.closure (generators d U) :=
        Subgroup.subset_closure (Or.inr ⟨⟨j,a j⟩,rfl⟩)
      have h := Subgroup.mul_mem _ ih gen
      rw [element_mul,zero_add] at h
      have E : (fun i=>F l i++single j (a j) i)=F (insert j l) := by
        funext i
        by_cases hi : i=j
        · subst i
          simp [F,hj,single_self]
        · simp [F,hi,single_other (a j) (Ne.symm hi)]
      rw [E] at h
      exact h
  have E : F Finset.univ=fun i=>[a i] := by funext i; simp [F]
  simpa only [E] using H Finset.univ

end Single

end Topology

#print axioms element_mul
#print axioms one_neighborhood_box
#print axioms identity_mem_deep
#print axioms commonShift_deep
#print axioms letter_deep
#print axioms singleton_suffix_return
#print axioms actual_letter_inverse_deep
#print axioms actual_generated_group_density
#print axioms tuple_letter_mem
end ConditionalPowers.JointClockSemigroup
