import MultiplicativeConvolutions.BareAffineSystem
import MultiplicativeConvolutions.OriginalCenteredSupport
import SimilarityDimension.Explicit

/-! Instantiate the existing exact-dimensionality theorem on the actual signed scalar system. No separation, algebraic parameter or entropy convergence assumption is imposed. -/
noncomputable section
namespace MultiplicativeConvolutions.ScalarExactInputs
open Set MeasureTheory Filter Topology Metric Module
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.UniformSubsystemLaw MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.SpareFixedPointExchange
open scoped ENNReal
variable {m : ℕ} [NeZero m] {K : Set ℝ}
def orientation (s : ℝ) : ℝ ≃ₗᵢ[ℝ] ℝ:=if 0≤s then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ
theorem signed_formula (s x : ℝ) : |s| • orientation s x=s*x:=by
  by_cases h : 0≤s
  · simp [orientation,h,abs_of_nonneg h,smul_eq_mul]
  · simp [orientation,h,abs_of_neg (lt_of_not_ge h),smul_eq_mul]
omit [NeZero m] in
theorem raw_fixed (C : CodingData K m) (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (b s : Fin m→ℝ) (h : ∀ j x,(C.S j).map x=b j+s j*x) :
    rawLaw C μ=∑ j : Fin m,μ {j} • (rawLaw C μ).map (fun x=>b j+s j*x):=by
  let M:=Measure.mapₗ C.code
  have H (j : Fin m) : M ((law μ).map (prepend j))=(rawLaw C μ).map (fun x=>b j+s j*x):=by
    change Measure.mapₗ C.code ((law μ).map (prepend j))=_
    rw [Measure.mapₗ_apply_of_measurable C.code_measurable,Measure.map_map C.code_measurable (prepend_measurable j),rawLaw,
      Measure.map_map (by fun_prop : Measurable (fun x : ℝ=>b j+s j*x)) C.code_measurable]
    apply congrArg (fun f=>(law μ).map f)
    funext w
    change C.code (prepend j w)=_
    rw [C.code_shift]
    exact h j (C.code w)
  calc
    _ = M (law μ):=(Measure.mapₗ_apply_of_measurable C.code_measurable _).symm
    _ = M (∑ j : Fin m,μ {j} • (law μ).map (prepend j)):=congrArg M (head_tail μ)
    _ = _:=by simp only [_root_.map_sum,map_smul,H]
omit [NeZero m] in
theorem scalar_full (C : CodingData K m) (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (b s : Fin m→ℝ) (h : ∀ j x,(C.S j).map x=b j+s j*x) (hn : (rawLaw C μ).support.Nontrivial)
    (z : ℝ) (V : Submodule ℝ ℝ) (hv : ∀ j x,x-z∈V→b j+s j*x-z∈V) : V=⊤:=by
  by_contra htop
  have hzero : ∀ v∈V,v=(0:ℝ):=by
    intro v hv
    by_contra hne
    apply htop
    apply top_unique
    intro x _
    have he:=V.smul_mem (x/v) hv
    rwa [smul_eq_mul,div_mul_cancel₀ x hne] at he
  have hfix (j) : (C.S j).map z=z:=by
    rw [h];exact sub_eq_zero.mp (hzero _ (hv j z (by simp)))
  have he : C.code=fun _=>z:=funext (code_common_fixedPoint C z hfix)
  have hdir : rawLaw C μ=Measure.dirac z:=by rw [rawLaw,he,Measure.map_const,measure_univ,one_smul]
  rw [hdir] at hn
  have hsub : (Measure.dirac z).support⊆{z}:=Measure.support_subset_of_isClosed isClosed_singleton (by simp)
  exact Set.not_nontrivial_singleton (hn.mono hsub)
omit [NeZero m] in
theorem exact_dimension (C : CodingData K m) (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (b s : Fin m→ℝ) (h : ∀ j x,(C.S j).map x=b j+s j*x) (hs : ∀ j,0 < |s j| ∧ |s j|<1)
    (hp : ∀ j,0<μ {j}) (hn : (rawLaw C μ).support.Nontrivial) :
    ∃ d : ℝ,0≤d ∧ ∀ᵐ x ∂rawLaw C μ,Tendsto (fun r=>Real.log ((rawLaw C μ).real (ball x r))/Real.log r) (𝓝[>] 0) (𝓝 d):=by
  let p (j : Fin m):=(μ {j}).toReal
  have hpos (j) : 0<p j:=ENNReal.toReal_pos (hp j).ne' (measure_ne_top _ _)
  have hsum : ∑ j : Fin m,p j=1:=by
    calc
      _ = (∑ j : Fin m,μ {j}).toReal := (ENNReal.toReal_sum (fun _ _=>measure_ne_top _ _)).symm
      _ = 1:=by simp
  have hf (z : ℝ) (V : Submodule ℝ ℝ) (hv : ∀ a x,x-z∈V→b a+ |s a| • orientation (s a) x-z∈V) : V=⊤:=
    scalar_full C μ b s h hn z V (by simpa only [signed_formula] using hv)
  have hstat:=raw_fixed C μ b s h
  have hnu : rawLaw C μ=∑ j,ENNReal.ofReal (p j) • (rawLaw C μ).map (fun x=>b j+ |s j| • orientation (s j) x):=by
    simpa only [signed_formula,p,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hstat
  obtain ⟨d,hd,_,hlocal,_,_⟩:=(SimilarityDimension.similarity_dimension_explicit p hpos hsum (fun j=>|s j|)
    (fun j=>orientation (s j)) b (fun j=>(hs j).1) (fun j=>(hs j).2) hf (rawLaw C μ) hnu).2.2
  exact ⟨d,hd,hlocal⟩
end MultiplicativeConvolutions.ScalarExactInputs
