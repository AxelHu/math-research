import MultiplicativeConvolutions.IntrinsicPrefixRate
import MultiplicativeConvolutions.CommonTransverseBudget
import MultiplicativeConvolutions.ClockObservationFiniteNet

/-! Remove the bookkeeping coefficient budget from the topology of the original rate. Every matrix is interior to a budget and every compact family fits continuously inside a single budget. -/
noncomputable section
namespace MultiplicativeConvolutions.GlobalOriginalRate
open Set Filter Topology MeasureTheory
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower MultiplicativeConvolutions.IntrinsicPrefixRate
open MultiplicativeConvolutions.CommonTransverseBudget MultiplicativeConvolutions.ClockObservationFiniteNet
open MultiplicativeConvolutions.ActualClockRescaling MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.HaarStationaryEntropyRate MultiplicativeConvolutions.CompactClockHarmonic
open MultiplicativeConvolutions.ClockHaarDensity MultiplicativeConvolutions.OriginalEntropyUniformLower
open scoped Classical ENNReal
variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} (C : ∀ i,CodingData (E i) (m i))
omit [Fintype J] in
theorem continuous_budget (j : J) : Continuous (fun P : J→I→ℝ=>diameterBudget P C j):=by
  simpa only [sub_zero] using continuous_diameterBudget_diff C (fun _ _=>0) j
theorem lsc_of_budget (D : (J→I→ℝ)→ℝ) (h : ∀ B : ℕ,LowerSemicontinuous (fun P : Budget (J:=J) C B=>D P.val)) :
    LowerSemicontinuous D:=by
  intro x a ha
  obtain ⟨B,P,hP,_⟩:=exists_common_budget x C
  let S : Set (J→I→ℝ):={y | ∀ j,diameterBudget y C j≤((B+1:ℕ):ℝ)}
  have hx (j) : diameterBudget x C j<((B+1:ℕ):ℝ):=by
    simpa only [hP] using ((P.property j).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self B) : (B:ℝ)<((B+1:ℕ):ℝ)))
  have hS : S∈𝓝 x:=by
    change ∀ᶠ y in 𝓝 x,∀ j,diameterBudget y C j≤((B+1:ℕ):ℝ)
    exact eventually_all.mpr (fun j=>((continuous_budget C j).continuousAt.eventually_lt_const (hx j)).mono (fun y hy=>hy.le))
  have hR : LowerSemicontinuous (S.restrict D):=h (B+1)
  have hAt:=lowerSemicontinuous_restrict_iff.mp hR x (fun j=>(hx j).le) a ha
  rwa [nhdsWithin_eq_nhds.mpr hS] at hAt
theorem compact_lift (K : Set (J→I→ℝ)) (hK : IsCompact K) :
    ∃ B : ℕ,∃ L : Set (Budget (J:=J) C B),IsCompact L ∧ Subtype.val '' L=K:=by
  choose c hc using fun j=>hK.bddAbove_image (continuous_budget C j).continuousOn
  let B:=⌈∑ j,|c j|⌉₊
  have hB (x : K) (j) : diameterBudget x.val C j≤(B:ℝ):=
    (hc j (mem_image_of_mem _ x.property)).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (fun i _=>abs_nonneg (c i)) (Finset.mem_univ j)).trans (Nat.le_ceil _)))
  let f (x : K) : Budget (J:=J) C B:=⟨x.val,hB x⟩
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp hK
  refine ⟨B,range f,isCompact_range (continuous_subtype_val.subtype_mk _),?_⟩
  ext x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩;exact y.2
  · intro hx;exact ⟨f ⟨x,hx⟩,mem_range_self _,rfl⟩

variable {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    [∀ i,NeZero (m i)]
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (s : ∀ i,Fin (m i)→ℝ) (hs₀ : ∀ i j,0 < |s i j|)
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) {δ : ℝ} (hδ : 0<δ)
    (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (maxLetter : ∀ i,Fin (m i)) (hMax : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (maxLetter i))
    (p : ∀ i,Fin (m i)→ℝ) (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) (H : Measure (clockGroup s)) [H.IsAddHaarMeasure]
    {W : ℝ} (hW : ∀ i j,clockDuration (s i) j≤W)
include hMaps hs₀ hde hs hδ hD hE hp hp1 hμ hW in
theorem intrinsic_global_lsc : LowerSemicontinuous (fun P : J→I→ℝ=>intrinsic C μ g s e hδ hE p H P):=by
  apply lsc_of_budget C
  intro B
  exact intrinsic_lowerSemicontinuous (J:=J) C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW
include hMaps hs₀ hde hs hδ hD hE hMax hp hp1 hμ hW in
theorem compact_original_increment (K : Set (J→I→ℝ)) (hK : IsCompact K) (u : ℝ) (hu : ∀ P∈K,u < intrinsic C μ g s e hδ hE p H P) :
    ∃ (B : ℕ) (M : ℝ),∀ P∈K,(∀ j,diameterBudget P C j≤B) ∧ ∀ v : admissible s maxLetter,∀ t r : ℝ,0≤t→0≤r→
      u*r-M≤entropyAt P C B μ g s (t+r) v.val-entropyAt P C B μ g s t v.val:=by
  obtain ⟨B,L,hL,rfl⟩:=compact_lift C K hK
  let D (P : Budget (J:=J) C B):=intrinsic C μ g s e hδ hE p H P.val
  have ht (P : Budget (J:=J) C B) :=(intrinsic_original_rate C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW P).1
  obtain ⟨M,hM⟩:=uniform_lower_increment_original_compact C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps maxLetter hMax p hp hp1 hμ H hW
    D (fun P=>(ht P).comp tendsto_natCast_atTop_atTop) L hL u (fun P hP=>hu P.val (mem_image_of_mem _ hP))
  refine ⟨B,M,?_⟩
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨P.property,hM P hP⟩
end MultiplicativeConvolutions.GlobalOriginalRate
