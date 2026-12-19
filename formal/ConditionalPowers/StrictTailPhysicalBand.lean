import ConditionalPowers.CompactPhysicalBand
import ConditionalPowers.OriginalFramedTail
import ConditionalPowers.OrthogonalChartBalls
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 750000
open MeasureTheory Set Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.StrictTailPhysicalBand
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedActiveCells StoppedCellWeights
  StoppedFloorCells StoppedDoubleDeletion BandDeletion LocalizedTail UnitAddTorus TorusChart TorusCell
  PowerExpansion DyadicEnergy GeometricMixtureDecay FixedKernelFrame TransverseParameterChart
variable {I : Type*} [Fintype I] [DecidableEq I] {Letters : I→Type*}
  [∀ i,Fintype (Letters i)] [∀ i,MeasurableSpace (Letters i)] [∀ i,MeasurableSingletonClass (Letters i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,FiniteDimensional ℝ (T i)] [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
  {F W J K : Type*} [Fintype J] [Fintype K]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
abbrev Target (k : ℕ) := EuclideanSpace ℝ (Fin k)

local instance kernelComplete {k:ℕ} (P:F→L[ℝ]Target k) : CompleteSpace P.ker := by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

/-- Strict dimension and the two cited source inputs produce the
common framed tail inside the proof. Only the original conditional prefix
convolution cap (Proposition 3.1), its deletion rate, and the given tube
test remain. The conclusion uses the original *unrestricted* law. -/
theorem from_prefix {k : ℕ} (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,Letters i→T i→L[ℝ] T i) (b' : ∀ i,Letters i→T i)
    (code : ∀ i,(ℕ→Letters i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b' i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,Letters i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    {bmin:ℝ} (hmin:0<bmin) (hd:∀ i a,bmin≤d i a)
    (pad : ∀ i,Letters i) (R₀ : ℝ) (hR₀ : 0≤R₀) (hr : ∀ a:Addr Letters,‖fun i=>code i (a i)‖≤R₀)
    (emb : (∀ i,T i)→L[ℝ] F) (aV : OrthonormalBasis K ℝ (Target k)) (b : OrthonormalBasis J ℝ W)
    [DiscreteTopology (lattice b)] [Countable (lattice b)]
    (e : ℕ ≃ (J→ℤ)) (N : ℕ) (hN : Module.finrank ℤ (lattice b)<N)
    (R : ℝ) (hR : 0≤R)
    (g : SchwartzMap (Target k) ℂ) (hg : HasCompactSupport (g : Target k→ℂ))
    (Ω : Set (Target k)) (hΩ : MeasurableSet Ω) (hΩR : Ω⊆closedBall 0 R) (hgΩ : ∀ z,z∉Ω → g z=0)
    (D : Set (F→L[ℝ] Target k)) (hD : IsCompact D) (hOnto : ∀ P∈D,Function.Surjective P)
    (KU : ℝ) (hKU : 0≤KU)
    (n : ℕ) (hn : 1≤n)
    (A_src A_tube : ℝ≥0∞) (hAs : A_src<∞) (hAp : A_tube<∞)
    (α η : ℝ) (hη : η<α) (e₁ : ℝ) (he₁ : 0<e₁)
    (C₁ : ℝ≥0∞) (hC₁ : C₁<∞)
    (dim:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ)
    (hsc:LowerSemicontinuous fun P:F→L[ℝ]Target k=>dim ((EuclideanTailCap.supMap k).comp (P.comp emb)))
    (hFull:∀ P∈D,dim ((EuclideanTailCap.supMap k).comp (P.comp emb))=k)
    (hinv:∀ P G,G∈closure (NormalizedWordOperator.frames L d pad) → dim (P.comp G)=dim P) :
    let μ := addressLaw p
    let ξ := μ.map (fun a:Addr Letters=>fun i=>code i (a i))
    DimensionSourceCap.UniformGridInput ξ dim → ∃ c:ℝ,0<c ∧ ∃ H : ℝ≥0∞,H<∞ ∧ ∃ O : Set (F→L[ℝ] Target k),IsOpen O ∧ D⊆O ∧ ∀ P∈O,
      ∃ Tr : F→L[ℝ] Coord F (Target k), ‖Tr‖≤1 ∧ (∀ x,‖Tr x‖=‖P.ker.orthogonalProjection x‖) ∧ ∀ (M : ℝ) (_ : 1≤M) (Nw : I→ℕ)
      (hNw : ∀ i x,Real.log M≤elapsed (d i) x (Nw i))
      (h : Words Letters Nw→ℝ)
      (U : W→L[ℝ](F→L[ℝ] Target k)) (_ : ‖U‖≤KU)
      (σ : Measure W) [IsFiniteMeasure σ] (_ : σ univ≤1) (_ : ∀ᵐ u ∂σ,‖u‖≤(1/4:ℝ)),
      let Wd := read d (fun _=>Real.log M) Nw hNw pad
      let pw := fun w=>μ.real (Wd ⁻¹' {w})
      let b₀ := fun w=>emb (shift L b' Nw pad w)
      let z := fun w=>M • P (b₀ w)
      let lab := label z
      let obs := fun t : Target k×W=>(P.ker.subtypeL.comp P.ker.orthogonalProjection) ((U t.2).adjoint (M⁻¹ • t.1))
      (∀ w,0≤h w) → (∀ w,h w≤pw w) →
      (∀ᵐ ζ ∂(volume : Measure (Target k)).restrict ((fun ζ=>M⁻¹ • ζ) ⁻¹' Ω),
        ∀ y,σ.map (fun u=>obs (ζ,u)) (closedBall y M⁻¹)≤A_tube*ENNReal.ofReal (M^(-α))) →
      (∀ c:labels z, let E := active lab h c; let pc := fun i:E=>kept lab pw h c i
        ∀ y,atomic (fun t:Fin n→E=>ENNReal.ofReal (powerWeight pc t)) (powerPosition (fun i:E=>(P.ker.subtypeL.comp P.ker.orthogonalProjection) (b₀ i))) (closedBall y M⁻¹)≤A_src*ENNReal.ofReal (M^(-(Module.finrank ℝ (Coord F (Target k)):ℝ)+η))) →
      ENNReal.ofReal (∑ w,(pw w-h w))≤C₁*ENNReal.ofReal (M^(-e₁)) →
      (∫⁻ u,bandNorm (dilated (𝓕⁻ (g : Target k→ℂ)) (M^2)) (ξ.map ((P+M⁻¹ • U u) ∘ emb)) ∂σ) ≤
       H*ENNReal.ofReal (M^(-c)) := by
  classical
  intro μ ξ hGrid
  let β:ℝ:=(α-η)/(2*(n:ℝ))
  have hb:0<β:=div_pos (sub_pos.mpr hη) (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
  let s:ℝ:=max 0 ((k:ℝ)-β/2)
  let dim₀:=fun P:F→L[ℝ]Target k=>dim ((EuclideanTailCap.supMap k).comp (P.comp emb))
  have hDs:D⊆dim₀ ⁻¹' Ioi s := by
    intro P hP
    change max 0 ((k:ℝ)-β/2)<dim₀ P
    rw [show dim₀ P=(k:ℝ) from hFull P hP]
    exact max_lt (Nat.cast_pos.mpr hk) (by linarith)
  obtain ⟨S,hS,hDS,hSS⟩:=exists_compact_between hD (hsc.isOpen_preimage _) hDs
  obtain ⟨γ,hγ,Cd,Cb,hCd,hCb,hTail⟩:=OriginalFramedTail.tail p L b' code hE rec d hL hmin hd pad R₀ hR₀ hr
    emb S hS s (le_max_left ..) dim (fun P hp=>hSS hp) hinv hGrid
  obtain ⟨hc,H,hH,O,hO,hDO,G⟩:=CompactPhysicalBand.compact_power p L b' code hE rec d hL pad R₀ hR₀ hr emb aV b e N hN
    R hR g hg Ω hΩ hΩR hgΩ D hD hOnto KU hKU n hn Cb A_src A_tube hCb hAs hAp α η hη e₁ γ he₁ hγ C₁ Cd hC₁ hCd
  refine ⟨_,hc,H,hH,O∩interior S,hO.inter isOpen_interior,fun P hP=>⟨hDO hP,hDS hP⟩,?_⟩
  intro P hp
  obtain ⟨Tr,hNorm,hGeom,hTr⟩:=G P hp.1
  refine ⟨Tr,hNorm,hGeom,?_⟩
  intro M hM Nw hNw h U hu σ _ hσ hbounded Wd pw b₀ z lab obs hh hle hTube hPow hdel
  obtain ⟨τ,inst,hdom,hmiss,hBall⟩:=hTail M hM
  letI:=inst
  apply hTr M hM Nw hNw h τ hdom U hu σ hσ hbounded hh hle _ _ hdel hmiss
  · filter_upwards [hTube] with ζ hζ
    intro y
    let f:=fun u:W=>(U u).adjoint (M⁻¹ • ζ)
    have hmf:Measurable f:=(((ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=F) (F:=Target k)).continuous.comp U.continuous).clm_apply continuous_const).measurable
    exact OrthogonalChartBalls.same_radius σ f (P.ker.subtypeL.comp P.ker.orthogonalProjection) Tr
      ((P.ker.subtypeL.comp P.ker.orthogonalProjection).continuous.measurable.comp hmf) (Tr.continuous.measurable.comp hmf)
      hGeom M⁻¹ _ hζ y
  intro c E pc
  refine ⟨?_,?_⟩
  swap
  · exact OrthogonalChartBalls.atomic_power n (fun t:Fin n→E=>ENNReal.ofReal (powerWeight pc t)) (fun i:E=>b₀ i)
      (P.ker.subtypeL.comp P.ker.orthogonalProjection) Tr hGeom M⁻¹ _ (hPow c)
  intro i y
  have hi:0<h i:=lt_of_le_of_ne (hh _) (Ne.symm (StoppedActiveCells.mem.mp i.property).2)
  have hn : (Wd ⁻¹' {i.val}).Nonempty := by
    by_contra hN
    have hpw := hi.trans_le (hle _)
    simp only [pw,Set.not_nonempty_iff_eq_empty.mp hN,measureReal_empty,lt_self_iff_false] at hpw
  refine (hBall P (interior_subset hp.2) Nw hNw i.val hn y).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
  apply Real.rpow_le_rpow_of_exponent_le hM
  rw [finrank_euclideanSpace_fin]
  have he: (k:ℝ)-β/2≤s := le_max_right _ _
  change -s≤-(k:ℝ)+β/2
  linarith
#print axioms from_prefix
end ConditionalPowers.StrictTailPhysicalBand
