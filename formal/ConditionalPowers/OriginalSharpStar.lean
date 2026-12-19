import ConditionalPowers.OriginalSharpCarrier
import ConditionalPowers.OriginalSharpCube
import ConditionalPowers.OriginalStarEndpoint
import ConditionalPowers.OriginalGraphProductExact
import ConditionalPowers.OriginalGraphRelabel
import ConditionalPowers.OriginalGraphSourceChart
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology Metric MeasureTheory Real
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalSharpStar
open OriginalSharpCarrier OriginalSharpModel OriginalGraphSourceChart OriginalGraphRelabel OriginalMixedStarEdges FibreMeasure
def set (a:ℕ) (N:Set ℝ):Set (Fin (a+1)→ℝ):=chart (E:=ℝ) a '' (OriginalSharpCube.cube a ×ˢN)
def m (a:ℕ) (σ:Measure ℝ):Measure (Fin (a+1)→ℝ):=((OriginalSharpCube.law a).prod σ).map (chart (E:=ℝ) a)
instance (a:ℕ) (σ:Measure ℝ) [IsProbabilityMeasure σ]:IsProbabilityMeasure (m a σ):=Measure.isProbabilityMeasure_map (chart a).measurable.aemeasurable
/-- For every k=a+1, actual k mixed observations at EVERY tuple of pins fail absolute continuity at source dimension k. The source uses a full-dimensional scalar null model; a star output failure is not inserted as an assumption. -/
theorem endpoint (a:ℕ) (N:Set ℝ) (σ:Measure ℝ) [IsProbabilityMeasure σ] (cp:IsCompact N)
    (carry:∀ᵐ y ∂σ,y∈N) (nul:volume N=0) (ed:exactLocal σ 1):
    let K:=set a N
    let ρ:=m a σ
    IsCompact K ∧ (∀ᵐ x ∂ρ,x∈K) ∧ exactLocal ρ (a+1:ℕ) ∧ dimH K=((a+1:ℕ):ℝ≥0∞) ∧ volume K=0 ∧
      ∀ (E':Fin (a+1)→Edge (E (a+1))) (p:Fin (a+1)→E (a+1)),
      let f:=actual E' p ∘ (EuclideanSpace.equiv (Fin (a+1)) ℝ).symm
      volume (f '' K)=0 ∧ ¬ρ.map f≪volume:=by
  classical
  intro K ρ
  let μ₀:=OriginalSharpCube.law a
  let S:=OriginalSharpCube.cube a
  have hS:IsCompact S:=isCompact_univ_pi fun _=>isCompact_Icc
  have car:=OriginalSharpCube.carried a
  have cubeED:exactLocal μ₀ (a:ℝ):=(dimensions μ₀ S car (Nat.cast_nonneg a) (OriginalSharpCube.bounds a)).1
  have e:=OriginalGraphProductExact.product _ _ cubeED ed
  have dim:exactLocal ρ ((a+1:ℕ):ℝ):=by simpa only [Nat.cast_add,Nat.cast_one] using exact_iso _ (chart a) (isometry a) e
  have hk:IsCompact K:=(hS.prod cp).image (isometry a).continuous
  have mass:∀ᵐ z ∂μ₀.prod σ,z∈S×ˢN:=by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ₀) (ν:=σ)).ae car,(Measure.quasiMeasurePreserving_snd (μ:=μ₀) (ν:=σ)).ae carry] with z h g;exact ⟨h,g⟩
  have supported:∀ᵐ z ∂ρ,z∈K:=(ae_map_iff (chart a).measurable.aemeasurable hk.measurableSet).mpr (mass.mono fun _ hx=>mem_image_of_mem _ hx)
  have mk:ρ K=1:=by rw [←measure_univ (μ:=ρ)];exact measure_congr (eventuallyEq_univ.mpr supported)
  have hdim:dimH K=((a+1:ℕ):ℝ≥0∞):=by
    refine le_antisymm ((dimH_mono (subset_univ K)).trans_eq (Real.dimH_univ_pi_fin _)) ?_
    simpa only [ENNReal.ofReal_natCast] using mass_lower ρ dim (s:=K) (mk ▸ one_ne_zero)
  let sets:=fun i:Fin (a+1)=>if i=Fin.last a then N else univ
  have z:=OriginalStarEndpoint.cube_null sets (Fin.last a) (by simpa [sets] using nul)
  have nullK:volume K=0:=by
    apply measure_mono_null _ z
    rintro _ ⟨⟨u,t⟩,⟨_,ht⟩,rfl⟩ i _
    by_cases eq:i=Fin.last a
    · subst i;simpa [sets,chart] using ht
    · simp [sets,eq]
  refine ⟨hk,supported,dim,hdim,nullK,?_⟩
  intro E' p
  obtain ⟨L,lf⟩:=OriginalMixedStarEdges.lip E' p
  let eqv:=(EuclideanSpace.equiv (Fin (a+1)) ℝ).symm
  have l:=lf.comp eqv.toContinuousLinearMap.lipschitz
  exact OriginalStarEndpoint.null_image K ρ (mk ▸ zero_lt_one) nullK _ l.lipschitzOnWith l.continuous.measurable
#print axioms endpoint
end ConditionalPowers.OriginalSharpStar
