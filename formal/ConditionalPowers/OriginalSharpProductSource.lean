import ConditionalPowers.OriginalSharpCarrier
import ConditionalPowers.OriginalSharpCube
import ConditionalPowers.OriginalAhlforsTransfer
import ConditionalPowers.OriginalCantorExample
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology Metric MeasureTheory Real
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalSharpProductSource
open OriginalSharpModel OriginalSharpProjection OriginalSharpPlaneObstruction OriginalSharpCarrier OriginalAhlforsSharp FibreMeasure
def box (a c:ℕ):Set (E a×E c):=cubeChart a c '' OriginalSharpCube.cube (a+c)
def boxLaw (a c:ℕ):Measure (E a×E c):=(OriginalSharpCube.law (a+c)).map (cubeChart a c)
instance (a c:ℕ):IsProbabilityMeasure (boxLaw a c):=Measure.isProbabilityMeasure_map (cubeChart a c).continuous.measurable.aemeasurable
theorem boxData (a c:ℕ):IsCompact (box a c) ∧ (∀ᵐ x ∂boxLaw a c,x∈box a c) ∧ Bounds (boxLaw a c) (box a c) (a+c:ℕ):=by
  have cmp:IsCompact (OriginalSharpCube.cube (a+c)):=isCompact_univ_pi fun _=>isCompact_Icc
  have img:=cmp.image (cubeChart a c).continuous
  refine ⟨img,?_,OriginalAhlforsTransfer.image _ _ (OriginalSharpCube.bounds _) _ (cubeChart a c).lipschitz (cubeChart a c).antilipschitz⟩
  exact (ae_map_iff (cubeChart a c).continuous.measurable.aemeasurable img.measurableSet).mpr ((OriginalSharpCube.carried _).mono (fun _ hx=>mem_image_of_mem _ hx))
def carrier (a c d:ℕ) (N:Set ℝ):Set (X a c d):=put a c d '' (box a c×ˢN)
def law (a c d:ℕ) (σ:Measure ℝ):Measure (X a c d):=((boxLaw a c).prod σ).map (embed a c d)
instance {a c d:ℕ} {σ:Measure ℝ} [IsProbabilityMeasure σ]:IsProbabilityMeasure (law a c d σ):=Measure.isProbabilityMeasure_map (embed a c d).continuous.measurable.aemeasurable
theorem transfer (a c d:ℕ) (N:Set ℝ) (σ:Measure ℝ) [IsProbabilityMeasure σ] (comp:IsCompact N) (car:∀ᵐ y ∂σ,y∈N) (nul:volume N=0) {s:ℝ} (hs:0≤s) (reg:Bounds σ N s):
    let B:=carrier a c d N
    let ρ:=law a c d σ
    IsCompact B ∧ (∀ᵐ x ∂ρ,x∈B) ∧ exactLocal ρ ((a+c:ℕ)+s) ∧ dimH B=ENNReal.ofReal ((a+c:ℕ)+s) ∧
    ∃ V:Submodule ℝ (X a c d),Module.finrank ℝ V=a+c ∧ dimH (OriginalGlobalSchubert.variety (a+1) V a)=(((a+1)*(c+d)-c:ℕ):ℝ≥0∞) ∧
      ∀ P∈OriginalGlobalSchubert.variety (a+1) V a,∃ K:Submodule ℝ (X a c d),
      Module.finrank ℝ K=a+1 ∧ P=K.starProjection ∧ NullImage K B ∧ Singular K ρ:=by
  intro B ρ
  obtain ⟨hx,bx,bds⟩:=boxData a c
  have reg':=OriginalAhlforsTransfer.product _ _ _ _ bds reg
  let lin:=embed a c d
  obtain ⟨H,_,anti⟩:=lin.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr (injective a c d))
  have img:=OriginalAhlforsTransfer.image _ _ reg' lin lin.lipschitz anti
  have cp:IsCompact B:=(hx.prod comp).image lin.continuous
  have mass:∀ᵐ z ∂(boxLaw a c).prod σ,z∈(box a c×ˢN):=by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=boxLaw a c) (ν:=σ)).ae bx,(Measure.quasiMeasurePreserving_snd (μ:=boxLaw a c) (ν:=σ)).ae car] with z h₁ h₂;exact ⟨h₁,h₂⟩
  have carry:∀ᵐ x ∂ρ,x∈B:=(ae_map_iff lin.continuous.measurable.aemeasurable cp.measurableSet).mpr (mass.mono (fun _ hx=>mem_image_of_mem lin hx))
  have data:=dimensions ρ B carry (s:=((a+c:ℕ):ℝ)+s) (by positivity) img
  exact ⟨cp,carry,data.1,data.2,actual a c d (box a c) N nul (boxLaw a c) σ bx car⟩
/-- Noninteger sharpness, including the actual product law and dimension of the example set. k=a+1, m=a+1+c+d and t=a+c+s, so ceil(t)-k=c. -/
theorem noninteger (a c d:ℕ) {s:ℝ} (hs:0<s) (hl:s<1):
    ∃ r:ℝ,0<r ∧ r<1/2 ∧ (∀ x,OriginalCantorCoding.code r x=(1-r)*OriginalCantorCoding.digit (x 0)+r*OriginalCantorCoding.code r (OriginalCantorCoding.shift x)) ∧
    let B:=carrier a c d (range (OriginalCantorCoding.code r))
    let ρ:=law a c d (OriginalCantorSource.source r)
    IsCompact B ∧ IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ,x∈B) ∧ exactLocal ρ ((a+c:ℕ)+s) ∧ dimH B=ENNReal.ofReal ((a+c:ℕ)+s) ∧
    ∃ V:Submodule ℝ (X a c d),Module.finrank ℝ V=a+c ∧ dimH (OriginalGlobalSchubert.variety (a+1) V a)=(((a+1)*(c+d)-c:ℕ):ℝ≥0∞) ∧
      ∀ P∈OriginalGlobalSchubert.variety (a+1) V a,∃ K:Submodule ℝ (X a c d),
      Module.finrank ℝ K=a+1 ∧ P=K.starProjection ∧ NullImage K B ∧ Singular K ρ:=by
  let r:ℝ:=(1/2:ℝ)^(1/s)
  have hr:0<r:=Real.rpow_pos_of_pos (by norm_num) _
  have cut:r<1/2:=Real.rpow_lt_self_of_lt_one (by norm_num) (by norm_num) ((one_lt_div hs).mpr hl)
  have rel:r^s=(2:ℝ)⁻¹:=by dsimp only [r];rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2),div_mul_cancel₀ 1 hs.ne',Real.rpow_one];ring
  have nul:=OriginalCantorNull.attractor hr cut
  letI:=OriginalCantorSource.probability hr.le (by linarith : r<1)
  have car:=OriginalCantorSource.carried hr.le (by linarith : r<1)
  have reg:Bounds (OriginalCantorSource.source r) (range (OriginalCantorCoding.code r)) s:=by
    refine ⟨r^s,((1-2*r)*r)^(-s),1-2*r,rpow_pos_of_pos hr _,rpow_pos_of_pos (by nlinarith) _,by linarith,?_⟩
    rintro _ ⟨x,rfl⟩ b hb small;exact OriginalCantorDimension.ahlfors hr cut hs rel x hb small
  have all:=transfer a c d _ _ nul.1 car nul.2.2.2 hs.le reg
  exact ⟨r,hr,cut,OriginalCantorCoding.recur hr.le (by linarith),all.1,inferInstance,all.2⟩
#print axioms transfer
#print axioms noninteger
end ConditionalPowers.OriginalSharpProductSource
