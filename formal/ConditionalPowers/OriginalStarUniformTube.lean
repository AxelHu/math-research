import ConditionalPowers.OriginalStarParamTube
import ConditionalPowers.OriginalStarRows
import Mathlib.Tactic
noncomputable section
open Set Metric Function MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalStarUniformTube
open OriginalStarMotion OriginalStarRows
variable {X U Z:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [TopologicalSpace Z]
local instance cX:CompleteSpace X:=FiniteDimensional.complete ℝ X
local instance cK {s:ℕ} (P:X→L[ℝ]V s):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
/-- One coefficient for an entire compact star patch, all stopped
source frames, all nonzero frequencies and all centers, obtained from
unscaled row motion and the original fixed-scalar source slab bounds.
No lower norm bound or transverse ball estimate is an input. -/
theorem cap {s:ℕ} (K:Set Z) (compact:IsCompact K)
    (P₀:Z→X→L[ℝ]V s) (D₀:Z→U→L[ℝ](X→L[ℝ]V s)) (C:Z→X≃L[ℝ]X) (θ:Z→V s)
    (hp:ContinuousOn P₀ K) (hd:ContinuousOn D₀ K) (hc:ContinuousOn (fun z=>(C z).toContinuousLinearMap) K)
    (hθ:ContinuousOn θ K) (sur:∀ z∈K,Surjective (P₀ z)) (hn:∀ z∈K,θ z≠0)
    (mot:∀ z∈K,∀ i:Fin s,∃ t:U,row (D₀ z t) i∉(P₀ z).toLinearMap.dualMap.range ∧
      ∀ j:Fin s,j≠i → row (D₀ z t) j=0)
    (S α A R K':ℝ) (hα:0≤α) (hA:0<A) (hR:0<R) (hK':0≤K'):
    ∃ Γ:ℝ≥0∞,Γ<∞ ∧ ∀ z∈K,∀ (M:ℝ),0<M →
    ∀ (μ:Measure U),μ univ≤1 → (∀ (L:U→L[ℝ]ℝ),‖L‖=1 → ∀ c r:ℝ,0<r → r≤1 →
      μ {w| |L w-c|≤r}≤ENNReal.ofReal (S*r^α)) →
    ∀ (B:U≃L[ℝ]U),‖B.symm.toContinuousLinearMap‖≤A → ∀ (p a:U),
    (∀ᵐ w ∂μ,‖B (w-p)‖<R) → ∀ (P:U→X→L[ℝ]V s) (dP:U→U→L[ℝ](X→L[ℝ]V s)),
    P a=P₀ z → dP a=D₀ z →
    (∀ x∈ball a (M⁻¹*R),HasFDerivAt P (dP x) x) →
    (∀ x∈ball a (M⁻¹*R),‖dP x-dP a‖≤K'*‖x-a‖) →
    let Q:=(P a).comp (C z).toContinuousLinearMap
    let U':=fun w:U=>M • ((P (a+M⁻¹ • B (w-p))-P a).comp (C z).toContinuousLinearMap)
    ∀ y:X,μ {w|dist (Q.ker.subtypeL (Q.ker.orthogonalProjection ((U' w).adjoint (θ z)))) y≤M⁻¹}≤
      Γ*ENNReal.ofReal (M^(-α)):=by
  obtain ⟨β,hβ,low⟩:=uniform K compact P₀ D₀ C θ hp hd hc hθ sur (fun z hz=>motion _ _ (mot z hz)) hn
  let f:=fun z=>‖(C z).toContinuousLinearMap‖*‖θ z‖
  obtain ⟨b,hb,bound⟩:∃ b:ℝ,0≤b ∧ ∀ z∈K,f z≤b:=by
    by_cases h:K.Nonempty
    · obtain ⟨z,hz,he⟩:=compact.exists_isMaxOn h (hc.norm.mul hθ.norm)
      exact ⟨f z,mul_nonneg (norm_nonneg _) (norm_nonneg _),fun _ hw=>he hw⟩
    · exact ⟨0,le_rfl,fun z hz=>False.elim (h ⟨z,hz⟩)⟩
  let G:=(max S 1)*((b*K'*R^2+1)/((β/A)/2))^α
  have hG:0≤G:=by dsimp [G];apply mul_nonneg ((zero_le_one:0≤(1:ℝ)).trans (le_max_right ..));apply Real.rpow_nonneg;positivity
  refine ⟨ENNReal.ofReal G,ENNReal.ofReal_lt_top,?_⟩
  intro z hz M hM μ hμ slabs B inv p a supp P dP Pz Dz d l Q U' y
  have e:=OriginalStarParamTube.tube μ hμ S α hα slabs M A R β K' b hM hA hR hβ hK' B inv p a supp P dP d l (C z) (θ z) (bound z hz) (Pz ▸ sur z hz) (by rw [Pz,Dz];exact low z hz) y
  rw [←ENNReal.ofReal_mul hG];exact e
#print axioms cap
end ConditionalPowers.OriginalStarUniformTube
