import MultiplicativeConvolutions.DenseSignedClockReach

/-! Topological closure form of actual signed-clock reachability,
including the zero-delay boundary of the paper's compact state space. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualClockReachClosure

open Filter Set Topology
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.SignedHaarStationarity
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.MultiArmIncomingBalance
open MultiplicativeConvolutions.ClockWordCylinder
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.DenseSignedClockReach
open scoped Classical BigOperators
variable {I : Type*} [Fintype I] {n : I→ℕ}

def reachedAfter (s : ∀ i,Fin (n i)→ℝ) (v : clockGroup s) (T : ℝ) : Set (clockGroup s) :=
  {y | ∃ t : ℝ,T≤t ∧ ∃ K : ℕ,∃ w : Words n K, w∈goodWords s t v K ∧ y=v+wordShift s t w}

def strictBand (s : ∀ i,Fin (n i)→ℝ) (B : I→ℝ) : Set (clockGroup s) :=
  {y | ∀ i,0<delay s i y ∧ delay s i y<B i}

omit [Fintype I] in
theorem tendsto_of_closeClock (y : ClockGroup I) (Y : ℕ→ClockGroup I)
    (hY : ∀ k : ℕ,closeClock (1/((k:ℝ)+1)) y (Y k)) :
    Tendsto Y atTop (𝓝 y) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply Tendsto.prodMk_nhds
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hlim : Tendsto (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := Metric.tendsto_atTop.mp hlim ε hε
    obtain ⟨N,hN⟩ := h1
    refine ⟨N,fun k hk=>?_⟩
    rw [Real.dist_eq]
    have hNk := hN k hk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hNk
    exact (hY k i).1.trans hNk
  · have hS : (fun k=>(Y k i).2)=(fun _ : ℕ=>(y i).2) := funext fun k=>(hY k i).2
    rw [hS]
    exact tendsto_const_nhds

variable [∀ i,NeZero (n i)]

theorem strictBand_subset_reachClosure (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0<clockDuration (s i) j)
    (v : clockGroup s) (b : ∀ i,Fin (n i)) (T : ℝ) :
    strictBand s (fun i=>clockDuration (s i) (b i)) ⊆ closure (reachedAfter s v T) := by
  intro y hy
  have H (k : ℕ) := dense_actual_reach s hs v y b (fun i=>(hy i).1) (fun i=>(hy i).2)
    T (ε:=1/((k:ℝ)+1)) (by positivity)
  choose t ht K w hw hclose using H
  let Y (k : ℕ) := v+wordShift s (t k) (w k)
  apply mem_closure_of_tendsto (b:=(atTop : Filter ℕ)) (f:=Y)
  · exact tendsto_subtype_rng.mpr (tendsto_of_closeClock y.val (fun k=>(Y k).val) hclose)
  · exact Filter.Eventually.of_forall fun k=>⟨t k,ht k,K k,w k,hw k,rfl⟩

omit [∀ i,NeZero (n i)] in
theorem stateSpace_eq_closure_strictBand (s : ∀ i,Fin (n i)→ℝ) (B : I→ℝ) :
    clockStateSpace s B=closure (strictBand s B) := by
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    intro y hy
    have hpos (i : I) : 0<B i-delay s i y := sub_pos.mpr ((hy i).2)
    obtain ⟨δ,hδ,hb⟩ := exists_common_lower (fun i=>B i-delay s i y) hpos
    let z (t : ℝ) : clockGroup s := y+⟨diagonal t,diagonal_mem_clockGroup s t⟩
    have hCont : Continuous z := by
      apply continuous_const.add
      exact (continuous_pi fun _=>continuous_id.prodMk continuous_const).subtype_mk _
    have h0 : z 0=y := by
      change y+⟨diagonal 0,diagonal_mem_clockGroup s 0⟩=y
      rw [show (⟨diagonal 0,diagonal_mem_clockGroup s 0⟩ : clockGroup s)=0 from rfl,add_zero]
    have hz (t : ℝ) (ht : 0<t ∧ t<δ) : z t∈strictBand s B := by
      intro i
      change 0<delay s i y+t ∧ delay s i y+t<B i
      exact ⟨by linarith [(hy i).1,ht.1],by linarith [hb i,ht.2]⟩
    have hc : 0∈closure (Ioo (0:ℝ) δ) := by
      rw [closure_Ioo (by linarith : (0:ℝ)≠δ)]
      exact ⟨le_rfl,hδ.le⟩
    have him := image_closure_subset_closure_image hCont (mem_image_of_mem z hc)
    rw [h0] at him
    have hsub : z '' Ioo (0:ℝ) δ ⊆ strictBand s B := by
      rintro _ ⟨t,ht,rfl⟩
      exact hz t ht
    exact closure_mono hsub him
  · exact closure_mono fun y hy i=>⟨(hy i).1.le,(hy i).2⟩

theorem stateSpace_subset_reachClosure (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0<clockDuration (s i) j)
    (v : clockGroup s) (b : ∀ i,Fin (n i)) (T : ℝ) :
    clockStateSpace s (fun i=>clockDuration (s i) (b i)) ⊆ closure (reachedAfter s v T) := by
  rw [stateSpace_eq_closure_strictBand]
  exact closure_minimal (strictBand_subset_reachClosure s hs v b T) isClosed_closure

end MultiplicativeConvolutions.ActualClockReachClosure
