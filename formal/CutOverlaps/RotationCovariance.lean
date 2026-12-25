import CutOverlaps.RotationRepresentations
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Finsupp.Span

/-! Transport an invariant finite-dimensional subspace to an orthogonal
representation in standard coordinates. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Covar
open Orbit Rotor CompactTurn
open Module.End InnerProductSpace
variable {Γ E : Type*} [Group Γ] [TopologicalSpace Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : Type*} [Fintype J]
  {ρ : Γ →* (E ≃ₗᵢ[ℝ] E)}

omit [Group Γ] in
theorem strong (f : Γ → Turn J) (cont : ∀ x, Continuous (fun h => f h x)) :
    Continuous f := by
  let graph := {p : Γ × Turn J | f p.1 = p.2}
  have closed : IsClosed graph := by
    have eq : graph = ⋂ x : Space J, {p : Γ × Turn J | f p.1 x = p.2 x} := by
      ext p
      simp only [graph,mem_setOf_eq,mem_iInter]
      exact DFunLike.ext_iff
    rw [eq]
    refine isClosed_iInter fun x => isClosed_eq ((cont x).comp continuous_fst) ?_
    exact ((matrix_isometry (K := J)).continuous.comp continuous_snd).clm_apply continuous_const
  rw [continuous_iff_isClosed]
  intro S cl
  have eq : f ⁻¹' S = Prod.fst '' (graph ∩ Prod.snd ⁻¹' S) := by
    ext x
    constructor
    · intro h
      exact ⟨(x,f x),⟨rfl,h⟩,rfl⟩
    rintro ⟨⟨a,b⟩,⟨(h : f a = b),hb⟩,rfl⟩
    change f a ∈ S
    rwa [h]
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (closed.inter (cl.preimage continuous_snd))

omit [TopologicalSpace Γ] in
def part (inv : ∀ g : Γ, ∀ x ∈ V, ρ g x ∈ V) (g : Γ) : V ≃ₗᵢ[ℝ] V where
  toFun x := ⟨ρ g x,inv g _ x.property⟩
  invFun x := ⟨ρ g⁻¹ x,inv g⁻¹ _ x.property⟩
  left_inv x := Subtype.ext (by
    change (ρ g⁻¹ * ρ g) x.val = x.val
    rw [←map_mul,inv_mul_cancel,map_one];rfl)
  right_inv x := Subtype.ext (by
    change (ρ g * ρ g⁻¹) x.val = x.val
    rw [←map_mul,mul_inv_cancel,map_one];rfl)
  map_add' x y := Subtype.ext (map_add (ρ g) x.val y.val)
  map_smul' t x := Subtype.ext (map_smul (ρ g) t x.val)
  norm_map' x := (ρ g).norm_map x.val

omit [TopologicalSpace Γ] in
def chart (inv : ∀ g : Γ, ∀ x ∈ V, ρ g x ∈ V) (e : V ≃ₗᵢ[ℝ] Space J) :
    Γ →* Turn J where
  toFun g := (e.symm.trans (part inv g)).trans e
  map_one' := by
    apply DFunLike.ext
    intro x
    have h : part inv 1 (e.symm x) = e.symm x := by
      apply Subtype.ext
      change ρ 1 (e.symm x).val = _
      rw [map_one]
      rfl
    change e (part inv 1 (e.symm x)) = x
    rw [h,e.apply_symm_apply]
  map_mul' g h := by
    apply DFunLike.ext
    intro x
    change e (part inv (g*h) (e.symm x)) =
      e (part inv g (e.symm (e (part inv h (e.symm x)))))
    rw [e.symm_apply_apply]
    apply congrArg e
    apply Subtype.ext
    change ρ (g*h) (e.symm x).val = ρ g (ρ h (e.symm x).val)
    rw [map_mul]
    rfl

theorem chart_continuous (co : ∀ x, Continuous (fun g => ρ g x))
    (inv : ∀ g : Γ, ∀ x ∈ V, ρ g x ∈ V) (e : V ≃ₗᵢ[ℝ] Space J) :
    Continuous (chart inv e) := by
  refine strong _ fun x => ?_
  exact e.continuous.comp ((co (e.symm x).val).subtype_mk fun g => inv g _ (e.symm x).property)


end Covar
end CutOverlaps.Dictionary.MetricCode
end

/-! Covariance of a continuous orbit in a real Hilbert space as a
compact symmetric operator. No dimension assumption on the space. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Covar
open Orbit Rotor CompactTurn
open Module.End InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {v : α → E} {A : E →L[ℝ] E} {x y : E} {c δ : ℝ}

def operator (μ : Measure α) (v : α → E) : E →L[ℝ] E :=
  ∫ a, rankOne ℝ (v a) (v a) ∂μ

omit [CompleteSpace E] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] in
theorem continuous_rank (cv : Continuous v) :
    Continuous (fun a => rankOne ℝ (v a) (v a)) := by
  exact (((rankOne ℝ : E →L[ℝ] E →L⋆[ℝ] E →L[ℝ] E).continuous).comp cv).clm_apply cv

omit [CompleteSpace E] in
theorem integrable_rank (μ : Measure α) [IsProbabilityMeasure μ] (cv : Continuous v) :
    Integrable (fun a => rankOne ℝ (v a) (v a)) μ :=
  (continuous_rank cv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem compact (μ : Measure α) [IsProbabilityMeasure μ] (cv : Continuous v) :
    IsCompactOperator (operator μ v) := by
  let C := compactOperator (RingHom.id ℝ) E E
  have cl : IsClosed (C : Set (E →L[ℝ] E)) := isClosed_setOf_isCompactOperator
  refine C.convex.integral_mem cl (Eventually.of_forall fun a => ?_) (integrable_rank μ cv)
  change IsCompactOperator (rankOne ℝ (v a) (v a))
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (v a))).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℝ (v a))

theorem bilinear (μ : Measure α) [IsProbabilityMeasure μ] (cv : Continuous v) (x y : E) :
    ⟪x,operator μ v y⟫ = ∫ a, ⟪x,v a⟫ * ⟪y,v a⟫ ∂μ := by
  have ia : Integrable (fun a => rankOne ℝ (v a) (v a) y) μ :=
    ((continuous_rank cv).clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [operator,ContinuousLinearMap.integral_apply (integrable_rank μ cv),←integral_inner ia]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  change ⟪x,⟪v a,y⟫ • v a⟫ = ⟪x,v a⟫ * ⟪y,v a⟫
  rw [inner_smul_right,real_inner_comm y,mul_comm]

theorem symmetric (μ : Measure α) [IsProbabilityMeasure μ] (cv : Continuous v) :
    (operator μ v).IsSymmetric := by
  intro x y
  change ⟪operator μ v x,y⟫ = ⟪x,operator μ v y⟫
  rw [real_inner_comm y,bilinear μ cv,bilinear μ cv]
  exact integral_congr_ae (Eventually.of_forall fun a => mul_comm _ _)

theorem quadratic (μ : Measure α) [IsProbabilityMeasure μ] (cv : Continuous v) (x : E) :
    ⟪x,operator μ v x⟫ = ∫ a, ⟪x,v a⟫ ^ 2 ∂μ := by
  simp only [bilinear μ cv,sq]


end Covar
end CutOverlaps.Dictionary.MetricCode
end

/-! A quadratic estimate on the eigenspaces of a compact symmetric
operator extends to the whole Hilbert space by orthogonality. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Covar
open Orbit Rotor CompactTurn
open Module.End InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {v : α → E} {A : E →L[ℝ] E} {x y : E} {c δ : ℝ}

theorem diagonal (sym : A.IsSymmetric) (s : Finset ℝ) {f g : ℝ → E}
    (hf : ∀ r, f r ∈ eigenspace A.toLinearMap r)
    (hg : ∀ r, g r ∈ eigenspace A.toLinearMap r) :
    ⟪∑ r ∈ s, f r, ∑ r ∈ s, g r⟫ = ∑ r ∈ s, ⟪f r,g r⟫ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
  intro j _ ne
  exact sym.orthogonalFamily_eigenspaces ne.symm ⟨_,hf i⟩ ⟨_,hg j⟩

theorem stable (r : ℝ) (h : x ∈ eigenspace A.toLinearMap r) :
    A x ∈ eigenspace A.toLinearMap r := by
  have e : A x = r • x := mem_eigenspace_iff.mp h
  rw [e]
  exact Submodule.smul_mem _ _ h

theorem sum_bound (sym : A.IsSymmetric) (T : E →L[ℝ] E)
    (inv : ∀ r, ∀ x ∈ eigenspace A.toLinearMap r, T x ∈ eigenspace A.toLinearMap r)
    (le : ∀ r, ∀ x ∈ eigenspace A.toLinearMap r, ⟪T x,A (T x)⟫ ≤ c * ‖x‖^2)
    (s : Finset ℝ) {f : ℝ → E} (hf : ∀ r, f r ∈ eigenspace A.toLinearMap r) :
    ⟪T (∑ r ∈ s, f r),A (T (∑ r ∈ s, f r))⟫ ≤ c * ‖∑ r ∈ s, f r‖^2 := by
  have it (r) := inv r _ (hf r)
  rw [map_sum,map_sum,diagonal sym s it (fun r => stable r (it r)),
    ←real_inner_self_eq_norm_sq,diagonal sym s hf hf,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_inner_self_eq_norm_sq]
  exact le i _ (hf i)

theorem spectral [CompleteSpace E] (hc : IsCompactOperator A) (sym : A.IsSymmetric)
    (T : E →L[ℝ] E)
    (inv : ∀ r, ∀ x ∈ eigenspace A.toLinearMap r, T x ∈ eigenspace A.toLinearMap r)
    (le : ∀ r, ∀ x ∈ eigenspace A.toLinearMap r, ⟪T x,A (T x)⟫ ≤ c * ‖x‖^2)
    (x : E) : ⟪T x,A (T x)⟫ ≤ c * ‖x‖^2 := by
  let L := ⨆ r, eigenspace A.toLinearMap r
  have all : L.topologicalClosure = ⊤ := by
    rw [←Submodule.orthogonal_orthogonal_eq_closure]
    have eq : Lᗮ = ⊥ := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc sym
    simp [eq]
  let S := {y : E | ⟪T y,A (T y)⟫ ≤ c * ‖y‖^2}
  have cl : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have sub : (L : Set E) ⊆ S := by
    intro y hy
    obtain ⟨f,hf,eq⟩ := (Submodule.mem_iSup_iff_exists_finsupp
      (fun r => eigenspace A.toLinearMap r) y).mp hy
    rw [←eq]
    exact sum_bound sym T inv le f.support hf
  exact closure_minimal sub cl (show x ∈ L.topologicalClosure by rw [all]; trivial)


end Covar
end CutOverlaps.Dictionary.MetricCode
end

/-! Uniform movement of bounded-dimensional invariant subspaces. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Covar
open Orbit Rotor CompactTurn
open Module.End InnerProductSpace
variable {Γ E : Type*} [Group Γ] [MetricSpace Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : Type*} [Fintype J]
  {ρ : Γ →* (E ≃ₗᵢ[ℝ] E)}
variable {K : Type*} [Fintype K] {m : ℕ} {L : ℝ}

def Speeds (Γ : Type*) [Group Γ] [MetricSpace Γ] (m : ℕ) (L : ℝ) : Prop :=
  ∀ j ≤ m, ∀ ρ : Γ →* Turn (Fin j), Continuous ρ →
    ∀ g : Γ, Rotor.step (ρ g) ≤ L * dist g 1

theorem derived_speeds (G : Subgroup (Turn K)) (m : ℕ) :
    ∃ L, 0 < L ∧ Speeds (derived G) m L := by
  obtain ⟨L,pos,le⟩ := Speed.bounded_rank G m
  refine ⟨L,pos,fun j hj π co g => ?_⟩
  simpa only [map_one,CompactTurn.dist_one] using le j hj π co g 1

theorem movement (speeds : Speeds Γ m L) (co : ∀ x, Continuous (fun g => ρ g x))
    (inv : ∀ g : Γ, ∀ x ∈ V, ρ g x ∈ V)
    [FiniteDimensional ℝ V] (dim : finrank ℝ V ≤ m) (g : Γ) (x : E) (hx : x ∈ V) :
    ‖ρ g x - x‖ ≤ L * dist g 1 * ‖x‖ := by
  let e := (stdOrthonormalBasis ℝ V).repr
  let z : V := ⟨x,hx⟩
  have speed := speeds _ dim (chart inv e) (chart_continuous co inv e) g
  have le := (step_eval (chart inv e g) (e z)).trans
    (mul_le_mul_of_nonneg_right speed (norm_nonneg _))
  change ‖e (part inv g (e.symm (e z))) - e z‖ ≤ _ at le
  rw [e.symm_apply_apply,←map_sub,e.norm_map,e.norm_map] at le
  exact le


end Covar
end CutOverlaps.Dictionary.MetricCode
end

/-! A Bessel estimate gives a rank bound for a high eigenvalue,
without any assertion about a Plancherel measure. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Covar
open Orbit Rotor CompactTurn
open Module.End InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {v : α → E} {A : E →L[ℝ] E} {x y : E} {c δ : ℝ}

theorem trace_bound (μ : Measure α) [IsProbabilityMeasure μ]
    (cv : Continuous v) (hi : ∀ a, ‖v a‖ ^ 2 ≤ c)
    {ι : Type*} [Fintype ι] {f : ι → E} (orth : Orthonormal ℝ f) :
    ∑ i, ⟪f i,operator μ v (f i)⟫ ≤ c := by
  have integ (i : ι) : Integrable (fun a => ⟪f i,v a⟫^2) μ :=
    ((continuous_const.inner cv).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [quadratic μ cv]
  rw [←integral_finset_sum _ (fun i _ => integ i)]
  calc
    _ ≤ ∫ _ : α, c ∂μ := by
      refine integral_mono (integrable_finset_sum _ fun i _ => integ i) (integrable_const _) ?_
      intro a
      have h := orth.sum_inner_products_le (v a) (s := Finset.univ)
      simpa only [Real.norm_eq_abs,sq_abs] using h.trans (hi a)
    _ = c := by simp

theorem rank_bound (μ : Measure α) [IsProbabilityMeasure μ]
    (cv : Continuous v) (hi : ∀ a, ‖v a‖ ^ 2 ≤ c) {r : ℝ}
    [FiniteDimensional ℝ (eigenspace (operator μ v).toLinearMap r)] :
    (finrank ℝ (eigenspace (operator μ v).toLinearMap r) : ℝ) * r ≤ c := by
  let V := eigenspace (operator μ v).toLinearMap r
  let e := stdOrthonormalBasis ℝ V
  let f (i) : E := (e i).val
  have orth : Orthonormal ℝ f := e.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have eq (i) : ⟪f i,operator μ v (f i)⟫ = r := by
    have h : operator μ v (f i) = r • f i := mem_eigenspace_iff.mp (e i).property
    rw [h,inner_smul_right,real_inner_self_eq_norm_sq,orth.norm_eq_one]
    ring
  have bound := trace_bound μ cv hi orth
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  exact bound


end Covar
end CutOverlaps.Dictionary.MetricCode
end

/-! Haar covariance commutes with the representation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Covar
open Orbit Rotor CompactTurn
open Module.End InnerProductSpace
variable {Γ E : Type*} [Group Γ] [MetricSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] [MeasurableMul Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ : Γ →* (E ≃ₗᵢ[ℝ] E)} {m : ℕ} {L c δ : ℝ}

variable (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (co : ∀ x, Continuous (fun g => ρ g x))

include co

theorem equivariant (g : Γ) (y x : E) :
    operator μ (fun h => ρ h y) (ρ g x) = ρ g (operator μ (fun h => ρ h y) x) := by
  apply ext_inner_left ℝ
  intro z
  obtain ⟨w,rfl⟩ := (ρ g).surjective z
  rw [(ρ g).inner_map_map,bilinear μ (co y),bilinear μ (co y)]
  rw [←integral_mul_left_eq_self (fun h => ⟪ρ g w,ρ h y⟫ * ⟪ρ g x,ρ h y⟫) g]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  change ⟪ρ g w,ρ (g*h) y⟫ * ⟪ρ g x,ρ (g*h) y⟫ = _
  rw [map_mul]
  change ⟪ρ g w,ρ g (ρ h y)⟫ * ⟪ρ g x,ρ g (ρ h y)⟫ = _
  rw [(ρ g).inner_map_map,(ρ g).inner_map_map]

theorem invariant (y : E) (r : ℝ) (g : Γ) (x : E)
    (hx : x ∈ eigenspace (operator μ (fun h => ρ h y)).toLinearMap r) :
    ρ g x ∈ eigenspace (operator μ (fun h => ρ h y)).toLinearMap r := by
  have eq : operator μ (fun h => ρ h y) x = r • x := mem_eigenspace_iff.mp hx
  apply mem_eigenspace_iff.mpr
  change operator μ (fun h => ρ h y) (ρ g x) = _
  rw [equivariant μ co,eq,map_smul]


end Covar
end CutOverlaps.Dictionary.MetricCode
end

/-! The low-eigenvalue alternative uses only the trivial displacement
bound. On every high-eigenvalue space the dimension estimate applies. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Covar
open Orbit Rotor CompactTurn
open Module.End InnerProductSpace
variable {Γ E : Type*} [Group Γ] [MetricSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] [MeasurableMul Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ : Γ →* (E ≃ₗᵢ[ℝ] E)} {m : ℕ} {L c δ : ℝ}

variable (μ : Measure Γ) [IsProbabilityMeasure μ]
    (co : ∀ x, Continuous (fun g => ρ g x))

include co

omit [MeasurableMul Γ] in
theorem trivial_bound (x y : E) :
    ⟪x,operator μ (fun h => ρ h y) x⟫ ≤ ‖y‖^2 * ‖x‖^2 := by
  have ia : Integrable (fun h => ⟪x,ρ h y⟫^2) μ :=
    ((continuous_const.inner (co y)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [quadratic μ (co y)]
  refine (integral_mono ia (integrable_const (‖y‖^2 * ‖x‖^2)) ?_).trans_eq (by simp)
  intro h
  have b := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) x (ρ h y)) 2
  rw [(ρ h).norm_map,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm] at b
  exact b

variable [μ.IsMulLeftInvariant]

theorem branch (speeds : Speeds Γ m L)
    (y : E) (pd : 0 < δ) (rank : ‖y‖^2 ≤ m * δ)
    (g : Γ) (r : ℝ) (x : E)
    (hx : x ∈ eigenspace (operator μ (fun h => ρ h y)).toLinearMap r) :
    ⟪ρ g x - x,operator μ (fun h => ρ h y) (ρ g x - x)⟫ ≤
      (4*δ + ‖y‖^2 * (L * dist g 1)^2) * ‖x‖^2 := by
  let V := eigenspace (operator μ (fun h => ρ h y)).toLinearMap r
  by_cases lo : r ≤ δ
  · have sub := V.sub_mem (invariant μ co y r g x hx) hx
    have eq : operator μ (fun h => ρ h y) (ρ g x - x) = r • (ρ g x-x) :=
      mem_eigenspace_iff.mp sub
    rw [eq,inner_smul_right,real_inner_self_eq_norm_sq,add_mul]
    apply le_add_of_le_of_nonneg _ (by positivity)
    have norm := norm_sub_le (ρ g x) x
    rw [(ρ g).norm_map,←two_mul] at norm
    exact (mul_le_mul_of_nonneg_right lo (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) norm 2) pd.le).trans_eq
        (by ring))
  have gt := lt_of_not_ge lo
  have pr := pd.trans gt
  letI : FiniteDimensional ℝ V := ContinuousLinearMap.finite_dimensional_eigenspace
    (compact μ (co y)) r pr.ne'
  have all (h : Γ) : ‖ρ h y‖ ^ 2 ≤ ‖y‖ ^ 2 := by rw [(ρ h).norm_map]
  have tr : (finrank ℝ V : ℝ) * r ≤ ‖y‖^2 := rank_bound μ (co y) all
  have dim : finrank ℝ V ≤ m := by
    have le := (mul_le_mul_of_nonneg_left gt.le (Nat.cast_nonneg (finrank ℝ V))).trans
      (tr.trans rank)
    exact_mod_cast (mul_le_mul_iff_left₀ pd).mp le
  have bound := movement speeds co (invariant μ co y r) dim g x hx
  rw [add_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  exact (trivial_bound μ co _ y).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bound 2)
      (sq_nonneg _)).trans_eq (by ring))


end Covar
end CutOverlaps.Dictionary.MetricCode
end

/-! Haar mean-square continuity of matrix coefficients is uniform over
bounded vectors and all continuous real orthogonal representations. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Covar
open Orbit Rotor CompactTurn
open Module.End InnerProductSpace
variable {Γ E : Type*} [Group Γ] [MetricSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] [MeasurableMul Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ : Γ →* (E ≃ₗᵢ[ℝ] E)} {m : ℕ} {L c δ : ℝ}

variable (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (co : ∀ x, Continuous (fun g => ρ g x))

include co

theorem mean_square (speeds : Speeds Γ m L)
    (x y : E) (pd : 0 < δ) (rank : ‖y‖^2 ≤ m * δ)
    (g : Γ) :
    (∫ a, ⟪ρ g x - x,ρ a y⟫ ^ 2 ∂μ) ≤
      (4*δ + ‖y‖^2 * (L * dist g 1)^2) * ‖x‖^2 := by
  let T := (ρ g).toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℝ E
  rw [←quadratic μ (co y)]
  refine spectral (compact μ (co y)) (symmetric μ (co y)) T ?_
    (branch μ co speeds y pd rank g) x
  intro r z hz
  exact Submodule.sub_mem _ (invariant μ co y r g z hz) hz

theorem quantitative (speeds : Speeds Γ m L)
    (x y : E) (pd : 0 < δ) (rank : c^2 ≤ m * δ)
    (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) (g : Γ) :
    (∫ a, (⟪ρ g x,ρ a y⟫ - ⟪x,ρ a y⟫)^2 ∂μ) ≤
      (4*δ + c^2 * (L * dist g 1)^2) * c^2 := by
  have sx := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have sy := pow_le_pow_left₀ (norm_nonneg _) hy 2
  simp only [←inner_sub_left]
  exact (mean_square μ co speeds x y pd (sy.trans rank) g).trans (mul_le_mul
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right sy (sq_nonneg _))) sx (sq_nonneg _)
    (by positivity))

omit co in
theorem modulus_of_speeds (all : ∀ m, ∃ L, 0 < L ∧ Speeds Γ m L)
    {η : ℝ} (pc : 0 < c) (pe : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : Γ, dist g 1 ≤ r →
      ∀ (R : Γ →* (E ≃ₗᵢ[ℝ] E)), (∀ x, Continuous (fun a => R a x)) →
      ∀ x y : E, ‖x‖ ≤ c → ‖y‖ ≤ c →
      (∫ a, (⟪R g x,R a y⟫ - ⟪x,R a y⟫)^2 ∂μ) ≤ η := by
  let q := η / (8*c^2)
  have pq : 0 < q := by unfold q; positivity
  obtain ⟨m,bound⟩ := exists_nat_gt (c^2/q)
  obtain ⟨B,pb,sp⟩ := all m
  let r := √η / (2*c^2*B)
  have pr : 0 < r := by unfold r; positivity
  refine ⟨r,pr,fun g d R co x y hx hy => ?_⟩
  have le := quantitative μ co sp x y pq ((div_lt_iff₀ pq).mp bound).le hx hy g
  apply le.trans
  have ds := pow_le_pow_left₀ (mul_nonneg pb.le dist_nonneg)
    (mul_le_mul_of_nonneg_left d pb.le) 2
  have high := mul_le_mul_of_nonneg_right
    (add_le_add (le_refl (4*q)) (mul_le_mul_of_nonneg_left ds (sq_nonneg c))) (sq_nonneg c)
  apply high.trans
  unfold q r
  field_simp
  nlinarith only [Real.sq_sqrt pe.le,pe]


end Covar
end CutOverlaps.Dictionary.MetricCode
end
