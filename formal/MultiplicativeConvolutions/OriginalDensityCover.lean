import MultiplicativeConvolutions.OriginalCylinderDensity
import MultiplicativeConvolutions.OriginalLocalCylinderPartition
/-! The first successful cylinders give an a.e. partition of addresses in the original analytic domain. Absolute continuity of their normalized outputs sums to absolute continuity of the entire restricted physical image. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalDensityCover
open Set Filter MeasureTheory
open MultiplicativeConvolutions.TrueCylinderResampling MultiplicativeConvolutions.TrueCylinderGeometry
open MultiplicativeConvolutions.RepresentativeDiscard MultiplicativeConvolutions.RootClockCylinders MultiplicativeConvolutions.FirstGoodCylinders
open MultiplicativeConvolutions.OriginalLocalCylinderPartition MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.GlobalAnalyticSublevel MultiplicativeConvolutions.BernoulliPrefixLaw
variable {I : Type*} [Fintype I] {m : I→ℕ} {E : I→Set ℝ} {q : ℕ}
abbrev V (q : ℕ):=EuclideanSpace ℝ (Fin q)
def hasDensity (θ : Measure (V q)) : Prop:=θ≪volume ∧ ∃ η : ℝ,0<η ∧ MemLp (fun y=>(θ.rnDeriv volume y).toReal) (ENNReal.ofReal (1+η)) volume
def localized (k : ℕ→Path m→Key m) (Q : Measure (Path m)) (O : Path m→V q) (region : Set (Path m)) : Prop:=
    ∃ g : ℕ→Key m→Prop,
    let A:=fun t : Tag k g=>piece k g t
    (⋃ t,A t)=ᵐ[Q]region ∧ Pairwise (fun t t'=>Disjoint (A t) (A t')) ∧
    ∀ t,MeasurableSet (A t) ∧ 0<Q (A t) ∧ hasDensity ((condition Q (A t)).map O)
theorem global_from_open (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (s : ∀ i,Fin (m i)→ℝ) {a W : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (hW₀ : 0<W) (hW : ∀ i j,clockDuration (s i) j≤W)
    (hp : ∀ i j,0<μ i {j}) {Ω : Set (I→ℝ)} (hΩ : MeasurableSet Ω) (F : (I→ℝ)→V q) (hF : Measurable F)
    {J : Type*} (U : J→Set (I→ℝ)) (hU : ∀ j,IsOpen (U j)) (hsub : ∀ j,U j⊆Ω)
    (hcover : ∀ᵐ w ∂pathLaw μ,point C w∈Ω→point C w∈⋃ j,U j)
    (hd : ∀ (j:J) (n:ℕ) (w:Path m),let A:={v | key s ha hA n v=key s ha hA n w}
      (∀ v∈A,point C v∈U j) → hasDensity ((condition (pathLaw μ) A).map (F ∘ point C))) :
    ((sourceLaw C μ).restrict Ω).map F ≪volume ∧ localized (fun n=>key s ha hA n) (pathLaw μ) (F ∘ point C) (point C ⁻¹' Ω) := by
  let P:=pathLaw μ
  haveI : IsProbabilityMeasure P:=inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i=>law (μ i))))
  let k:=fun n : ℕ=>key s ha hA n
  let g:=whole C s ha hA U
  let A:=fun t : Tag k g=>piece k g t
  have hreg : (point C ⁻¹' ⋃ j,U j)=ᵐ[P](point C ⁻¹' Ω):=hcover.mono (fun w hw=>propext
    ⟨fun h=>by obtain ⟨j,hj⟩:=mem_iUnion.mp h;exact hsub j hj,hw⟩)
  obtain ⟨hunion,hdis,hm,hsum⟩:=original_partition C s ha hA U hW₀ hW hU P
  have hone (t : Tag k g) : MeasurableSet (A t) ∧ 0<P (A t) ∧ hasDensity ((condition P (A t)).map (F ∘ point C)):=by
    obtain ⟨w,hw⟩:=t.property.1
    have he : A t={v | key s ha hA t.val.1 v=key s ha hA t.val.1 w}:=by
      change key s ha hA t.val.1 w=t.val.2 at hw;rw [hw];rfl
    obtain ⟨hM,j,hj⟩:=hm t
    refine ⟨hM,he ▸ cell_positive μ s ha hA hp t.val.1 w,?_⟩
    rw [he];exact hd j t.val.1 w (fun v hv=>hj v (show v∈A t by rw [he];exact hv))
  refine ⟨?_,g,hunion ▸ hreg,hdis,hone⟩
  rw [←point_law C μ,Measure.restrict_map (point_continuous C).measurable hΩ,Measure.map_map hF (point_continuous C).measurable]
  change (P.restrict (point C ⁻¹' Ω)).map _ ≪volume
  rw [←Measure.restrict_congr_set hreg,hsum,Measure.map_sum (hF.comp (point_continuous C).measurable).aemeasurable]
  apply Measure.absolutelyContinuous_sum_left
  intro t
  have hh:=(hone t).2.2.1
  change ((condition P (A t)).map (F ∘ point C))≪volume at hh
  rw [condition,Measure.map_smul] at hh
  exact (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))).trans hh
end MultiplicativeConvolutions.OriginalDensityCover
