import MultiplicativeConvolutions.AveragedClockCoupling
import Mathlib.Algebra.Order.Floor.Defs

/-! The actual Cesàro averages share a modulus on the compact state
space, uniformly for averaging durations at least one. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockAverageEquicontinuity

open Filter MeasureTheory Set Topology
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.AveragedClockCoupling
open scoped Classical BigOperators
variable {I : Type*} [Fintype I] {n : I→ℕ}

theorem uniform_displacement_modulus {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] (S : Set G) (hS : IsCompact S)
    (f : G→ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ d in 𝓝 (0:G),∀ y z : G,y∈S→z∈S→y-z=d→|f y-f z|<ε := by
  let D : Set (G×G) := (S ×ˢ S) ∩ {p | ε≤|f p.1-f p.2|}
  let g : G×G→G := fun p=>p.1-p.2
  have hC : Continuous (fun p : G×G=>|f p.1-f p.2|) :=
    ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs
  have hD : IsCompact D := (hS.prod hS).inter_right (isClosed_le continuous_const hC)
  have hg : Continuous g := continuous_fst.sub continuous_snd
  have hClosed : IsClosed (g '' D) := (hD.image hg).isClosed
  have h0 : (0:G)∈(g '' D)ᶜ := by
    rintro ⟨⟨y,z⟩,hyz,he⟩
    have H : y-z=0 := he
    have h := hyz.2
    change ε≤|f y-f z| at h
    rw [sub_eq_zero.mp H,sub_self,abs_zero] at h
    exact hε.not_ge h
  filter_upwards [hClosed.isOpen_compl.mem_nhds h0] with d hd y z hy hz he
  by_contra! h
  exact hd ⟨(y,z),⟨⟨hy,hz⟩,h⟩,he⟩

theorem average_equicontinuity_on_clockSpace (s : ∀ i,Fin (n i)→ℝ)
    (hs : ∀ i j,0 < |s i j|) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
    (B : I→ℝ) (hB : ∀ i j,clockDuration (s i) j≤B i)
    (f : clockGroup s→ℝ) (hf : Continuous f) {M : ℝ} (hM : 0≤M) (hfB : ∀ y,|f y|≤M)
    (v : clockGroup s) (hv : v∈clockStateSpace s B) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ w in 𝓝[clockStateSpace s B] v,∀ T : ℝ,1≤T→
      |averageReal s ha hA μ T f v-averageReal s ha hA μ T f w|<ε := by
  let S := clockStateSpace s B
  let K := 2*M*(1/a+2)
  let δ := ε/(2*(K+1))
  have hK : 0≤K := by
    dsimp [K]
    exact mul_nonneg (by positivity) (by positivity)
  have hδ : 0<δ := div_pos hε (by linarith)
  have hD := uniform_displacement_modulus S (isCompact_stateSpace s B) f hf
    (show 0<ε/2 by linarith)
  have ht : Tendsto (fun w : clockGroup s=>v-w) (𝓝 v) (𝓝 0) := by
    have H : ContinuousAt (fun w : clockGroup s=>v-w) v :=
      (continuous_const.sub continuous_id).continuousAt
    simpa only [ContinuousAt,sub_self] using H
  have hmod := ht.eventually hD
  have hGap : Continuous (fun w : clockGroup s=>∑ i,|delay s i v-delay s i w|) :=
    continuous_finset_sum _ fun i _=>(continuous_const.sub (continuous_delay s i)).abs
  have hNear : ∀ᶠ w in 𝓝 v, (∑ i,|delay s i v-delay s i w|)<δ :=
    (isOpen_lt hGap continuous_const).mem_nhds (show (∑ i,|delay s i v-delay s i v|)<δ by simpa using hδ)
  have hEV : ∀ᶠ w in 𝓝[S] v,w∈S := self_mem_nhdsWithin
  filter_upwards [hEV,hmod.filter_mono nhdsWithin_le_nhds,hNear.filter_mono nhdsWithin_le_nhds]
    with w hw hm hnear T hT
  let N := ⌈T/a⌉₊
  have hTa : 0≤T/a := div_nonneg (by linarith) ha.le
  have hN : T≤(N:ℝ)*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hNa : (N:ℝ)<T/a+1 := Nat.ceil_lt_add_one hTa
  have hT' : 0<T := by linarith
  have hBound : ((N:ℝ)+1)/T≤1/a+2 := by
    apply (div_le_iff₀ hT').mpr
    have he : T/a+2≤(1/a+2)*T := by nlinarith [show (1/a)*T=T/a by ring]
    exact (by linarith [hNa] : (N:ℝ)+1≤T/a+2).trans he
  have hAver := averaged_time_coupling s ha hA μ hs v w (fun i=>(stateSpace_delays s B v hv i).1)
    hT' N hN f hf.measurable hM (show 0≤ε/2 by linarith) hfB (fun x t ht he=>
      (hm _ _ (groupAdvance_preserves_stateSpace s hs ha hA B hB v hv x ht.1)
        (groupAdvance_preserves_stateSpace s hs ha hA B hB w hw x ht.1) he).le)
  have hsum0 : 0≤∑ i,|delay s i v-delay s i w| := Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hu : (2*M*((N:ℝ)+1)*(∑ i,|delay s i v-delay s i w|))/T≤
      K*(∑ i,|delay s i v-delay s i w|) := by
    change _ ≤ (2*M*(1/a+2))*(∑ i,|delay s i v-delay s i w|)
    have hU := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBound (show 0≤2*M by positivity)) hsum0
    convert hU using 1; ring
  have hsmall : K*(∑ i,|delay s i v-delay s i w|)<ε/2 := by
    have H := mul_lt_mul_of_pos_left hnear (show 0<K+1 by linarith)
    have he : (K+1)*δ=ε/2 := by
      dsimp [δ]
      field_simp [show K+1≠0 by linarith]
    nlinarith
  linarith

end MultiplicativeConvolutions.ClockAverageEquicontinuity
