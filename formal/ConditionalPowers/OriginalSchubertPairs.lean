import ConditionalPowers.OriginalSchubertToSource
import ConditionalPowers.OriginalPairRanks
import Mathlib.Tactic
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalSchubertPairs
variable {S X Z Y T P:Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
/-- One countable Schubert union (independent of the Frostman measure)
suffices for almost every genuine parameter/address pair to have all
proper strict rank tests, full target rank and the generic source rank. -/
theorem pairs {ι:Type*} [Countable ι] (μ:Measure S) [SFinite μ] (E:S→X) (ce:Continuous E)
    (U:Set X) (ou:IsOpen U) (zero:∀ f:X→ℝ,AnalyticOnNhd ℝ f U → (∃ z∈U,f z≠0) → ∀ᵐ x ∂(μ.map E).restrict U,f x≠0)
    (G:X→Z) (an:AnalyticOnNhd ℝ G U) (H:Z→L[ℝ]Y) (T':Z→L[ℝ]T) (coord:∀ z,H z=0 → T' z=0 → z=0)
    (C:P→L[ℝ](T→L[ℝ]Y)) (sur:Surjective C) (V:ι→Submodule ℝ X) (whole:ι)
    (h:ι→ℝ) (hw:h whole=0) (pos:∀ i,i≠whole → 0<h i) (t:ℝ)
    (dim:∀ i,∃ x∈U,t≤OriginalAnalyticRankTests.rankOn G (V i) x+h i) (r:ℕ)
    (upper:∀ x∈U,Module.finrank ℝ (fderiv ℝ G x).range≤r) (hit:∃ x∈U,Module.finrank ℝ (fderiv ℝ G x).range=r):
    let k:=Module.finrank ℝ Y
    let b:=Module.finrank ℝ P
    let Q:=fun a:P=>H+(C a).comp T'
    ∃ (W:ι→Submodule ℝ Z) (L:Set (ι×ℕ)),
      let Bad:=⋃ l:L,{a:P|OriginalSchubertExceptions.rankOn H T' C (W l.val.1) a≤l.val.2}
      (∀ i,t≤Module.finrank ℝ (W i)+h i) ∧
      (∀ l∈L,l.2<k ∧ l.2≤Module.finrank ℝ (W l.1) ∧ (l.2:ℝ)+h l.1≤k) ∧ MeasurableSet Bad ∧
      (∀ l:L,dimH {a:P|OriginalSchubertExceptions.rankOn H T' C (W l.val.1) a≤l.val.2}≤
          ((b-(k-l.val.2)*(Module.finrank ℝ (W l.val.1)-l.val.2):ℕ):ℝ≥0∞)) ∧ dimH Bad≤((b-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ∧
      ∀ ν:Measure P,(∀ᵐ a ∂ν,a∉Bad) → ∀ᵐ z ∂ν.prod (μ.restrict (E ⁻¹' U)),
        E z.2∈U ∧ Module.finrank ℝ (fderiv ℝ G (E z.2)).range=r ∧ Surjective ((Q z.1).comp (fderiv ℝ G (E z.2))) ∧
        ∀ i,i≠whole → (k:ℝ)<Module.finrank ℝ (((Q z.1).comp (fderiv ℝ G (E z.2))).comp (V i).subtypeL).range+h i:=by
  intro k b Q
  obtain ⟨W,L,cost,valid,each,bound,ae⟩:=OriginalSchubertToSource.source (μ.map E) U ou zero G an H T' coord C sur V whole h hw pos t dim
  refine ⟨W,L,cost,valid,?_,each,bound,?_⟩
  · apply MeasurableSet.iUnion;intro i
    let B:P→(W i.val.1)→L[ℝ]Y:=fun a=>(H.comp (W i.val.1).subtypeL)+(C a).comp (T'.comp (W i.val.1).subtypeL)
    have cont:Continuous B:=continuous_const.add (C.continuous.clm_comp continuous_const)
    have op:=OriginalPairRanks.opened univ isOpen_univ B cont.continuousOn (fun n=>i.val.2<n) (fun _ _ le h=>h.trans_le le)
    have eq:{a:P|OriginalSchubertExceptions.rankOn H T' C (W i.val.1) a≤ i.val.2}={a:P|a∈univ ∧ i.val.2<Module.finrank ℝ (B a).range}ᶜ:=by ext;simp [B,OriginalSchubertExceptions.rankOn]
    rw [eq];exact op.measurableSet.compl
  · intro ν good
    have cg:=an.fderiv_of_isOpen ou
    obtain ⟨w,hw',atw⟩:=hit
    have src:∀ᵐ x ∂(μ.map E).restrict U,Module.finrank ℝ (fderiv ℝ G x).range=r:=by
      filter_upwards [OriginalAnalyticRank.maximal (μ.map E) U zero _ cg w hw',ae_restrict_mem ou.measurableSet] with x hx u
      exact le_antisymm (upper x u) (atw ▸ hx)
    have addr {p:X→Prop} (hp:∀ᵐ x ∂(μ.map E).restrict U,p x):∀ᵐ x ∂μ.restrict (E ⁻¹' U),p (E x):=by
      rw [Measure.restrict_map ce.measurable ou.measurableSet] at hp;exact ae_of_ae_map ce.measurable.aemeasurable hp
    exact OriginalPairRanks.pairs μ ν (E ⁻¹' U) (ou.preimage ce) Q (continuous_const.add (C.continuous.clm_comp continuous_const))
      (fun x=>fderiv ℝ G (E x)) (cg.continuousOn.comp ce.continuousOn (fun _ hz=>hz)) V whole h r k rfl (addr src) (fun x hx=>upper (E x) hx)
      (good.mono (fun a h=>addr (ae a h)))
#print axioms pairs
end ConditionalPowers.OriginalSchubertPairs
