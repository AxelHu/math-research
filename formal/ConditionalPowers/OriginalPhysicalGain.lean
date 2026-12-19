import ConditionalPowers.StrictTailPhysicalBand
import ConditionalPowers.OriginalStrictWindow
import ConditionalPowers.OriginalFullPower
import ConditionalPowers.OriginalActiveWeights
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 950000
open MeasureTheory Set Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalPhysicalGain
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

open Real PhysicalJointRows
/-- Original Proposition 4.2 under the cited compact projection entropy
and dimension/frame invariance. The true parameter tube is the only
small-ball input: both positive source restrictions, their deletion
budgets, the number of copies, and all neighborhoods are constructed.
The conclusion tests the full uncut source product. -/
theorem gain {k : ℕ} (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,Letters i→T i→L[ℝ] T i) (b' : ∀ i,Letters i→T i)
    (code : ∀ i,(ℕ→Letters i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b' i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,Letters i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin:0<bmin) (hd:∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,Letters i) (R₀ : ℝ) (hR₀ : 0≤R₀) (hr : ∀ a:Addr Letters,‖fun i=>code i (a i)‖≤R₀)
    (emb : (∀ i,T i)→L[ℝ] F) (aV : OrthonormalBasis K ℝ (Target k)) (b : OrthonormalBasis J ℝ W)
    [DiscreteTopology (lattice b)] [Countable (lattice b)]
    (e : ℕ ≃ (J→ℤ)) (N : ℕ) (hN : Module.finrank ℤ (lattice b)<N)
    (R : ℝ) (hR : 0≤R)
    (g : SchwartzMap (Target k) ℂ) (hg : HasCompactSupport (g : Target k→ℂ))
    (Ω : Set (Target k)) (hΩ : MeasurableSet Ω) (hΩR : Ω⊆closedBall 0 R) (hgΩ : ∀ z,z∉Ω → g z=0)
    (D : Set (F→L[ℝ] Target k)) (hD : IsCompact D) (hOnto : ∀ P∈D,Function.Surjective P)
    (KU : ℝ) (hKU : 0≤KU)
    (hdim:k<Module.finrank ℝ F) (A_tube:ℝ≥0∞) (hAp:A_tube<∞) (α:ℝ) (hα:0<α)
    (dim:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (joint:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (hsc:LowerSemicontinuous fun P:F→L[ℝ]Target k=>dim ((EuclideanTailCap.supMap k).comp (P.comp emb)))
    (hscJ:LowerSemicontinuous fun z:(F→L[ℝ]Target k)×Metric.sphere (0:F) 1=>
      joint ((join ((EuclideanTailCap.supMap k).comp z.1) (innerSL ℝ z.2.val)).comp emb))
    (hFull:∀ P∈D,dim ((EuclideanTailCap.supMap k).comp (P.comp emb))=k)
    (hStrict:∀ P∈D,∀ v:F,‖v‖=1 → P v=0 → (k:ℝ)<joint ((join ((EuclideanTailCap.supMap k).comp P) (innerSL ℝ v)).comp emb))
    (hinv:∀ P G,G∈closure (NormalizedWordOperator.frames L d pad) → dim (P.comp G)=dim P)
    (hinvJ:∀ P G,G∈closure (NormalizedWordOperator.frames L d pad) → joint (P.comp G)=joint P) :
    let μ:=addressLaw p
    let ξ:=μ.map (fun a:Addr Letters=>fun i=>code i (a i))
    DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    ∃ c:ℝ,0<c ∧ ∃ H:ℝ≥0∞,H<∞ ∧ ∃ O:Set (F→L[ℝ]Target k),IsOpen O ∧ D⊆O ∧ ∀ P∈O,
      ∀ (M:ℝ),1≤M → ∀ (U:W→L[ℝ](F→L[ℝ]Target k)),‖U‖≤KU →
      ∀ (σ:Measure W) [IsFiniteMeasure σ],σ univ≤1 → (∀ᵐ u ∂σ,‖u‖≤(1/4:ℝ)) →
      let obs:=fun t:Target k×W=>(P.ker.subtypeL.comp P.ker.orthogonalProjection) ((U t.2).adjoint (M⁻¹ • t.1))
      (∀ᵐ ζ ∂(volume : Measure (Target k)).restrict ((fun ζ=>M⁻¹ • ζ) ⁻¹' Ω),
        ∀ y,σ.map (fun u=>obs (ζ,u)) (closedBall y M⁻¹)≤A_tube*ENNReal.ofReal (M^(-α))) →
      (∫⁻ u,bandNorm (dilated (𝓕⁻ (g : Target k→ℂ)) (M^2)) (ξ.map ((P+M⁻¹ • U u) ∘ emb)) ∂σ)≤H*ENNReal.ofReal (M^(-c)) := by
  classical
  intro μ ξ Hgrid Hjoint
  let l:=Module.finrank ℝ F-Module.finrank ℝ (Target k)
  have hTk:Module.finrank ℝ (Target k)=k:=finrank_euclideanSpace_fin
  have hdim':Module.finrank ℝ F=k+l:=by dsimp [l];rw [hTk];omega
  have hl:0<l:=by omega
  let η:=min (α/2) ((l:ℝ)/2)
  have hη:0<η:=lt_min (by positivity) (by positivity)
  have hηα:η<α:=(min_le_left ..).trans_lt (by linarith)
  have hηl:η≤l:=(min_le_right ..).trans (by have : 0≤(l:ℝ):=Nat.cast_nonneg _;linarith)
  let D₀:=fun P:F→L[ℝ]Target k=>dim ((EuclideanTailCap.supMap k).comp (P.comp emb))
  let D₁:=fun z:(F→L[ℝ]Target k)×Metric.sphere (0:F) 1=>joint ((join ((EuclideanTailCap.supMap k).comp z.1) (innerSL ℝ z.2.val)).comp emb)
  obtain ⟨δ,hδ,Hwin⟩:=OriginalStrictWindow.window D hD hOnto D₀ D₁ hsc hscJ hFull (fun P hP v hv=>hStrict _ hP _ (by simpa only [mem_sphere_zero_iff_norm] using v.property) hv)
  let Γ:=closure (NormalizedWordOperator.frames L d pad)
  obtain ⟨ρ,hρ,Hsrc⟩:=OriginalFullPower.flatten p L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀ hr emb hk hl hdim' δ η hδ hη hηl dim joint Γ subset_closure
    (fun V hv _=>by simpa only [Γ,closure_closure] using hv) hinv hinvJ Hgrid Hjoint
  obtain ⟨S,hS,hDS,hSurj,hDs,hJs⟩:=Hwin ρ hρ
  obtain ⟨q,hq,e₀,he₀,C₀,hC₀,Kp,hKp,HP⟩:=Hsrc S hS hSurj hDs (fun P hp v hv hPv=>hJs P hp ⟨v,mem_sphere_zero_iff_norm.mpr hv⟩ hPv)
  obtain ⟨c,hc,H,hH,O,hO,hDO,Hband⟩:=StrictTailPhysicalBand.from_prefix hk p L b' code hE rec d hL hmin hd pad R₀ hR₀ hr emb
    aV b e N hN R hR g hg Ω hΩ hΩR hgΩ D hD hOnto KU hKU q hq (ENNReal.ofReal Kp) A_tube ENNReal.ofReal_lt_top hAp α η hηα e₀ he₀ (ENNReal.ofReal C₀) ENNReal.ofReal_lt_top dim hsc hFull hinv Hgrid
  refine ⟨c,hc,H,hH,O∩interior S,hO.inter isOpen_interior,fun P hp=>⟨hDO hp,hDS hp⟩,?_⟩
  intro P hp M hM U hU σ _ hσ hb obs hTube
  let Nw:=fun (_:I)=>⌈log M/bmin⌉₊
  let ht:=PhysicalSimilarityCriterion.horizon hmin d hd (log M)
  let Tm:=read d (fun _=>log M) Nw ht pad
  let pw:=fun w=>μ.real (Tm ⁻¹' {w})
  let b₀:=fun w=>emb (shift L b' Nw pad w)
  let z:=fun w=>M • P (b₀ w)
  let lab:=label z
  obtain ⟨bad,hdel,Hcap⟩:=HP P (interior_subset hp.2) M hM Nw ht
  let h:=fun w=>if w∈bad then 0 else pw w
  obtain ⟨Tr,_,hTr,hBand⟩:=Hband P hp.1
  apply hBand M hM Nw ht h U hU σ hσ hb (fun w=>by change 0≤(if w∈bad then 0 else pw w);exact ite_nonneg (le_refl _) measureReal_nonneg)
    (fun w=>by change (if w∈bad then 0 else pw w)≤pw w;split <;> first | exact measureReal_nonneg | exact le_rfl) hTube
  · intro c E pc
    let Q:=P.ker.subtypeL.comp P.ker.orthogonalProjection
    have ht':∀ x,‖Q x‖=‖Tr x‖:=fun x=>(hTr x).symm
    have H':=OrthogonalChartBalls.atomic_power q (fun t:Fin q→E=>ENNReal.ofReal (powerWeight pc t)) (fun i:E=>b₀ i.val) Tr Q ht' M⁻¹ _ (Hcap c Tr hTr)
    have hl':Module.finrank ℝ (Coord F (Target k))=l:=finrank_euclideanSpace_fin
    intro y;refine (H' y).trans_eq ?_
    rw [hl',show -(l:ℝ)+η=-((l:ℝ)-η) by ring,←ENNReal.ofReal_mul hKp]
  · rw [←ENNReal.ofReal_mul hC₀]
    apply ENNReal.ofReal_le_ofReal
    have eq:=OriginalActiveWeights.deleted μ Tm (measurable_read _ _ _ _ _) bad
    refine le_trans (le_of_eq ?_) (eq.le.trans hdel)
    apply Finset.sum_congr rfl;intro w _
    by_cases hw:w∈bad
    · simp only [h,if_pos hw];rfl
    · change pw w-(if w∈bad then 0 else pw w)=pw w-_;simp only [if_neg hw];rfl
#print axioms gain
end ConditionalPowers.OriginalPhysicalGain
