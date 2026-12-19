import ConditionalPowers.OriginalSharpProductSource
import ConditionalPowers.OriginalBiLipDimension
import ConditionalPowers.OriginalGraphProductExact
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology Metric MeasureTheory Real
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalSharpInteger
open OriginalSharpProductSource OriginalSharpProjection OriginalSharpPlaneObstruction OriginalSharpCarrier OriginalSharpModel FibreMeasure
/-- At the integer endpoint one must NOT assume uniform one-dimensional Ahlfors bounds for a singular scalar factor. Only exact dimension of its natural projected measure enters. -/
theorem from_scalar (a c d:ℕ) (N:Set ℝ) (σ:Measure ℝ) [IsProbabilityMeasure σ] (comp:IsCompact N)
    (car:∀ᵐ y ∂σ,y∈N) (nul:volume N=0) (dim:exactLocal σ 1):
    let B:=carrier a c d N
    let ρ:=law a c d σ
    IsCompact B ∧ IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ,x∈B) ∧ exactLocal ρ ((a+c+1:ℕ):ℝ) ∧ dimH B=((a+c+1:ℕ):ℝ≥0∞) ∧
    ∃ V:Submodule ℝ (X a c d),Module.finrank ℝ V=a+c ∧ dimH (OriginalGlobalSchubert.variety (a+1) V a)=(((a+1)*(c+d)-c:ℕ):ℝ≥0∞) ∧
      ∀ P∈OriginalGlobalSchubert.variety (a+1) V a,∃ K:Submodule ℝ (X a c d),
      Module.finrank ℝ K=a+1 ∧ P=K.starProjection ∧ NullImage K B ∧ Singular K ρ:=by
  intro B ρ
  obtain ⟨hx,bx,bds⟩:=boxData a c
  have base:=dimensions _ _ bx (Nat.cast_nonneg _) bds
  have prod:=OriginalGraphProductExact.product _ _ base.1 dim
  let F:=embed a c d
  obtain ⟨H,_,anti⟩:=F.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr (injective a c d))
  have ed:exactLocal ρ ((a+c+1:ℕ):ℝ):=by simpa only [Nat.cast_add,Nat.cast_one] using OriginalBiLipDimension.image _ F F.lipschitz anti prod
  have cp:IsCompact B:=(hx.prod comp).image F.continuous
  have mass:∀ᵐ z ∂(boxLaw a c).prod σ,z∈(box a c×ˢN):=by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=boxLaw a c) (ν:=σ)).ae bx,(Measure.quasiMeasurePreserving_snd (μ:=boxLaw a c) (ν:=σ)).ae car] with z h k;exact ⟨h,k⟩
  have carry:∀ᵐ x ∂ρ,x∈B:=(ae_map_iff F.continuous.measurable.aemeasurable cp.measurableSet).mpr (mass.mono fun _ h=>mem_image_of_mem F h)
  have low:((a+c+1:ℕ):ℝ≥0∞)≤dimH B:=by
    have p:ρ B=1:=by rw [←measure_univ (μ:=ρ)];exact measure_congr (eventuallyEq_univ.mpr carry)
    simpa only [ENNReal.ofReal_natCast] using mass_lower ρ ed (s:=B) (p ▸ one_ne_zero)
  have up:dimH B≤((a+c+1:ℕ):ℝ≥0∞):=by
    calc
      _≤dimH (box a c×ˢN):=F.lipschitz.dimH_image_le _
      _≤dimH (univ:Set ((E a×E c)×ℝ)):=dimH_mono (subset_univ _)
      _=_:=by rw [Real.dimH_of_nonempty_interior (by simp)];simp [E,Module.finrank_prod]
  exact ⟨cp,inferInstance,carry,ed,le_antisymm up low,actual a c d _ _ nul _ σ bx car⟩
#print axioms from_scalar
end ConditionalPowers.OriginalSharpInteger
