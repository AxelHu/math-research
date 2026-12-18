import ConditionalPowers.JointClockSemigroup
import ConditionalPowers.LongestLetterStop
import Mathlib.Tactic

/-! A late positive word followed by the prescribed longest letters
is an actual shortest clock prefix on every arm, not just an
algebraically attainable product. -/
noncomputable section
namespace ConditionalPowers.ClockReachable
open Filter Set Topology Multiplicative OrdinaryStop ClockComposition LongestLetterStop
open ClockReturnWords JointClockSemigroup

variable {A : Type*}

def prefixCode (pad : A) (w : List A) (k : ℕ) : A := w[k]?.getD pad

theorem prefixCode_cons_drop (pad a : A) (w : List A) :
    drop (prefixCode pad (a::w)) 1=prefixCode pad w := by
  funext k
  simp only [drop,prefixCode,Nat.add_comm 1 k,List.getElem?_cons_succ]

theorem elapsed_prefixCode (d : A→ℝ) (pad : A) (w : List A) :
    elapsed d (prefixCode pad w) w.length=(w.map d).sum := by
  induction w with
  | nil => simp only [List.length_nil,elapsed,Finset.range_zero,Finset.sum_empty,List.map_nil,List.sum_nil]
  | cons a w ih =>
    simp only [List.length_cons]
    rw [Nat.add_comm w.length 1,elapsed_add,prefixCode_cons_drop,ih]
    simp [elapsed,prefixCode]

theorem prefixCode_end (pad a : A) (w : List A) :
    prefixCode pad (w++[a]) w.length=a := by
  simp only [prefixCode,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
    Option.getD_some]

theorem read_prefixCode (pad : A) (w : List A) :
    List.ofFn (fun k : Fin w.length=>prefixCode pad w k)=w := by
  apply List.ext_getElem (by rw [List.length_ofFn])
  intro k _ hk
  rw [List.getElem_ofFn]
  simp only [prefixCode,List.getElem?_eq_getElem hk,Option.getD_some]

theorem cut_reads_appended_letter (d : A→ℝ) (hd : ∀ a,0≤d a)
    (pad a : A) (w : List A) (s t : ℝ) (N : ℕ)
    (hN : ∀ z,t-s≤elapsed d z N)
    (hr : 0≤s+((w++[a]).map d).sum-t ∧ s+((w++[a]).map d).sum-t<d a) :
    let z := prefixCode pad (w++[a])
    let n := cutIndex d (t-s) N hN z
    n=w.length+1 ∧ List.ofFn (fun k : Fin n=>z k)=w++[a] := by
  dsimp only
  let z := prefixCode pad (w++[a])
  have hlen : (w++[a]).length = w.length+1 := by
    simp only [List.length_append,List.length_singleton]
  have H := elapsed_prefixCode d pad (w++[a])
  rw [hlen] at H
  have he : cutIndex d (t-s) N hN z=w.length+1 := by
    rw [cut_succ_iff_residual _ hd]
    rw [show elapsed d z (w.length+1)=((w++[a]).map d).sum from H,
      show z w.length=a from prefixCode_end pad a w]
    exact hr
  refine ⟨he,?_⟩
  change List.ofFn (fun k : Fin (cutIndex d (t-s) N hN z)=>z k)=w++[a]
  rw [he,←hlen]
  exact read_prefixCode pad (w++[a])


theorem finite_duration_uniform_cut [Fintype A] [Nonempty A]
    (d : A→ℝ) (hd : ∀ a,0<d a) (t : ℝ) : ∃ k : ℕ,∀ z : ℕ→A,t≤elapsed d z k := by
  classical
  let B : Finset ℝ := Finset.univ.image d
  have hb : B.Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨d a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  let ε := B.min' hb
  have he : 0<ε := by
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (B.min'_mem hb)
    change 0<B.min' hb
    rw [←ha]
    exact hd a
  obtain ⟨k,hk⟩ := exists_nat_ge (t/ε)
  refine ⟨k,fun z=>?_⟩
  exact ((div_le_iff₀ he).mp hk).trans (elapsed_lower d z k ε
    (fun a=>B.min'_le _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)))

section State
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {C G : I→Type*} [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)]
variable [∀ i,IsTopologicalGroup (G i)]

def delay (x : Joint G) (i : I) : ℝ := toAdd (x i).1

omit [Fintype I] [DecidableEq I] [∀ i,Group (G i)] [∀ i,IsTopologicalGroup (G i)] in
theorem continuous_delay (i : I) : Continuous (fun x : Joint G=>delay x i) :=
  continuous_toAdd.comp (continuous_fst.comp (continuous_apply i))

def inside (b : I→ℝ) : Set (Joint G) := {x | ∀ i,delay x i∈Ioo 0 (b i)}

omit [DecidableEq I] [∀ i,Group (G i)] [∀ i,IsTopologicalGroup (G i)] in
theorem inside_open (b : I→ℝ) : IsOpen (inside (G:=G) b) := by
  have H : inside (G:=G) b=⋂ i, (fun x : Joint G=>delay x i) ⁻¹' Ioo 0 (b i) := by
    ext x
    simp only [inside,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_preimage]
  rw [H]
  exact isOpen_iInter_of_finite fun i=>isOpen_Ioo.preimage (continuous_delay i)

omit [Fintype I] [DecidableEq I] in
theorem target_pullback_mem {x y u : Joint G} {V : Set (Joint G)} (hV : V∈𝓝 y) :
    (fun e=>x*e*u) ⁻¹' V ∈ 𝓝 (x⁻¹*y*u⁻¹) := by
  have H : Continuous (fun e=>x*e*u) := (continuous_const.mul continuous_id).mul continuous_const
  have E : x*(x⁻¹*y*u⁻¹)*u=y := by group
  exact H.continuousAt.tendsto (show V∈𝓝 (x*(x⁻¹*y*u⁻¹)*u) by rwa [E])


def halfOpen (b : I→ℝ) : Set (Joint G) := {x | ∀ i,delay x i∈Ico 0 (b i)}

omit [DecidableEq I] in
theorem halfOpen_subset_closure_inside {H : Subgroup (Joint G)}
    (hs : ∀ t,commonShift t∈H) (b : I→ℝ) :
    ((H:Set (Joint G)) ∩ halfOpen b) ⊆ closure ((H:Set (Joint G)) ∩ inside b) := by
  intro x hx
  let f (q : ℝ) := commonShift (-q)*x
  have hf : Continuous f := by
    apply Continuous.mul _ continuous_const
    apply continuous_pi
    intro i
    change Continuous (fun q : ℝ=>(ofAdd (-(-q)),(1:G i)))
    exact (continuous_ofAdd.comp (continuous_neg.comp continuous_neg)).prodMk continuous_const
  have hf0 : f 0=x := by
    have E : commonShift (G:=G) 0=1 := by
      funext i
      exact Prod.ext (by change -(0:ℝ)=0; exact neg_zero) rfl
    dsimp only [f]
    rw [neg_zero,E,one_mul]
  let F : Filter ℝ := 𝓝[Ioi (0:ℝ)] 0
  letI : F.NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hf' : Tendsto f F (𝓝 x) := by
    rw [←hf0]
    exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hf'
  have hp : ∀ᶠ q in F,0<q := self_mem_nhdsWithin
  have hlt (i : I) : ∀ᶠ q in F,delay (f q) i<b i :=
    ((continuous_delay i).continuousAt.tendsto.comp hf').eventually_lt_const (hx.2 i).2
  filter_upwards [hp,Filter.eventually_all.mpr hlt] with q hq hU
  refine ⟨H.mul_mem (hs (-q)) hx.1,fun i=>⟨?_ ,hU i⟩⟩
  change 0 < -(-q)+delay x i
  have hz := (hx.2 i).1
  linarith only [hq,hz]

omit [DecidableEq I] in
theorem halfOpen_closure_eq_inside_closure {H : Subgroup (Joint G)}
    (hs : ∀ t,commonShift t∈H) (b : I→ℝ) :
    closure ((H:Set (Joint G)) ∩ halfOpen b)=closure ((H:Set (Joint G)) ∩ inside b) := by
  apply Subset.antisymm
  · exact closure_minimal (halfOpen_subset_closure_inside hs b) isClosed_closure
  · exact closure_mono (fun _ hx=>⟨hx.1,fun i=>⟨(hx.2 i).1.le,(hx.2 i).2⟩⟩)

variable [∀ i,Fintype (C i)] [∀ i,Nonempty (C i)] [∀ i,DecidableEq (C i)]
variable [∀ i,CompactSpace (G i)] [∀ i,FirstCountableTopology (G i)]

/-- Near an interior state, append the given final-letter tuple.
The entire observed prefix ends exactly at that tuple in the
ordinary shortest-prefix parser. -/
theorem actual_stop_reaches_inside
    (d : ∀ i,C i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,C i→G i)
    (a : ∀ i,C i) (x y : Joint G)
    (hx : x∈(Subgroup.closure (generators d U)).topologicalClosure)
    (hy : y∈(Subgroup.closure (generators d U)).topologicalClosure)
    (hyin : y∈inside (fun i=>d i (a i)))
    (n : ℕ) {V : Set (Joint G)} (hV : V∈𝓝 y) :
    ∃ t : ℝ,(n:ℝ)≤t ∧ ∃ w : ∀ i,List (C i), (∀ i b,n≤(w i).count b) ∧
      x*element d U t (fun i=>w i++[a i])∈V ∧
      ∀ i,∃ k : ℕ, ∃ h : ∀ z : ℕ→C i,t-delay x i≤elapsed (d i) z k,
        let code := prefixCode (a i) (w i++[a i])
        let m := cutIndex (d i) (t-delay x i) k h code
        m=(w i).length+1 ∧ List.ofFn (fun j : Fin m=>code j)=w i++[a i] := by
  let Γ := (Subgroup.closure (generators d U)).topologicalClosure
  let u := element d U 0 (fun i=>[a i])
  have hu : u∈Γ := Subgroup.le_topologicalClosure _ (tuple_letter_mem d U a)
  have htarget : x⁻¹*y*u⁻¹∈Γ := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hx) hy) (Γ.inv_mem hu)
  let W := V ∩ inside (fun i=>d i (a i))
  have hW : W∈𝓝 y := inter_mem hV ((inside_open _).mem_nhds hyin)
  obtain ⟨t,ht,w,hw,hwW⟩ := actual_generated_group_density d hd U htarget n
    (target_pullback_mem (x:=x) (u:=u) hW)
  change x*element d U t w*u∈W at hwW
  rw [mul_assoc,show u=element d U 0 (fun i=>[a i]) from rfl,element_mul,add_zero] at hwW
  refine ⟨t,ht,w,hw,hwW.1,fun i=>?_⟩
  obtain ⟨k,hk⟩ := finite_duration_uniform_cut (d i) (hd i) (t-delay x i)
  refine ⟨k,hk,?_⟩
  apply cut_reads_appended_letter (d i) (fun b=>(hd i b).le)
  have HR : delay (x*element d U t (fun j=>w j++[a j])) i∈Ioo 0 (d i (a i)) :=
    hwW.2 i
  change delay x i+(((w i++[a i]).map (d i)).sum-t)∈Ioo 0 (d i (a i)) at HR
  exact ⟨by linarith only [HR.1],by linarith only [HR.2]⟩

/-- The actual sampled states obtained from independent infinite codes
whose stopped words have the indicated depth. The chosen pad letters
merely extend the finite words; no event needs to prescribe them. -/
def attainable (d : ∀ i,C i→ℝ) (U : ∀ i,C i→G i) (pad : ∀ i,C i)
    (x : Joint G) (n : ℕ) : Set (Joint G) :=
  {q | ∃ t : ℝ,(n:ℝ)≤t ∧ ∃ w : ∀ i,List (C i), (∀ i b,n≤(w i).count b) ∧
    q=x*element d U t w ∧ ∀ i,∃ k : ℕ,
      ∃ h : ∀ z : ℕ→C i,t-delay x i≤elapsed (d i) z k,
        let code := prefixCode (pad i) (w i)
        let m := cutIndex (d i) (t-delay x i) k h code
        List.ofFn (fun j : Fin m=>code j)=w i}

/-- With the chosen last letters of maximal duration on their arms,
this is the dense reachability assertion for the paper's state space. -/
theorem attainable_dense_in_state_space
    (d : ∀ i,C i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,C i→G i)
    (a : ∀ i,C i) (x : Joint G)
    (hx : x∈(Subgroup.closure (generators d U)).topologicalClosure) (n : ℕ) :
    closure ((↑(Subgroup.closure (generators d U)).topologicalClosure : Set (Joint G)) ∩
      halfOpen (fun i=>d i (a i))) ⊆ closure (attainable d U a x n) := by
  let Γ := (Subgroup.closure (generators d U)).topologicalClosure
  have hS (t : ℝ) : commonShift t∈Γ :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inl ⟨t,rfl⟩))
  rw [halfOpen_closure_eq_inside_closure hS]
  apply closure_minimal _ isClosed_closure
  intro y hy
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨t,ht,w,hw,hWV,hstop⟩ := actual_stop_reaches_inside d hd U a x y hx hy.1 hy.2 n hV
  refine ⟨_,hWV,⟨t,ht,fun i=>w i++[a i],?_ ,rfl,?_⟩⟩
  · intro i b
    rw [List.count_append]
    exact (hw i b).trans (Nat.le_add_right _ _)
  · intro i
    obtain ⟨k,hk,_,hr⟩ := hstop i
    exact ⟨k,hk,hr⟩


end State
#print axioms finite_duration_uniform_cut
#print axioms halfOpen_closure_eq_inside_closure
#print axioms read_prefixCode
#print axioms cut_reads_appended_letter
#print axioms actual_stop_reaches_inside
#print axioms attainable_dense_in_state_space
end ConditionalPowers.ClockReachable
