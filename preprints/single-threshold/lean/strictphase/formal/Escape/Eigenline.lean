import Escape.Recurrence
import Escape.Menu

/-! # Real spectral projection and positive rescalings of words -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Escape
open MeasureTheory FlagRecovery.Barrier RowWalk
open FlagRecovery.Barrier.Irreducible

section Dominant

open Polynomial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {A : Module.End ℝ V} {a : ℝ} {q : Polynomial ℝ}

/-- A nonzero algebraically simple real root, strictly dominant in the complex spectrum. -/
def Proximal (A : Module.End ℝ V) : Prop :=
  ∃ (a : ℝ) (q : Polynomial ℝ), a ≠ 0 ∧ A.charpoly = (X-C a)*q ∧
    ∀ z : ℂ, (q.map Complex.ofRealHom).IsRoot z → ‖z‖ < |a|

lemma leading (hch : A.charpoly = (X-C a)*q)
    (hr : ∀ z : ℂ, (q.map Complex.ofRealHom).IsRoot z → ‖z‖ < |a|) :
    q.eval a ≠ 0 ∧ ∃ z : V, z ≠ 0 ∧ A.eigenspace a = Submodule.span ℝ {z} := by
  have he : q.eval a ≠ 0 := by
    intro h
    have hh := hr (Complex.ofRealHom a) (by rw [IsRoot,eval_map,eval₂_at_apply,h,map_zero])
    change ‖(a:ℂ)‖ < |a| at hh
    simp [Complex.norm_real] at hh
  have hv : A.HasEigenvalue a := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    (by simp [IsRoot,hch])
  obtain ⟨z,hz⟩ := hv.exists_hasEigenvector
  obtain ⟨hm,hn⟩ := Module.End.hasEigenvector_iff.mp hz
  have hle := (Submodule.span_singleton_le_iff_mem _ _).mpr hm
  have hu := LinearMap.finrank_eigenspace_le A a
  have h₀ : (X-C a)*q ≠ 0 := hch ▸ A.charpoly_monic.ne_zero
  rw [hch,rootMultiplicity_mul h₀,rootMultiplicity_X_sub_C,if_pos rfl,
    rootMultiplicity_eq_zero (show ¬ q.IsRoot a from he),add_zero] at hu
  refine ⟨he,z,hn,(Submodule.eq_of_le_of_finrank_eq hle
    ((Submodule.finrank_mono hle).antisymm ?_)).symm⟩
  rwa [finrank_span_singleton hn]

def proj (A : Module.End ℝ V) (a : ℝ) (q : Polynomial ℝ) : Module.End ℝ V :=
  (q.eval a)⁻¹ • aeval A q

lemma proj_mem (hch : A.charpoly = (X-C a)*q) (x : V) :
    proj A a q x ∈ A.eigenspace a := by
  have h := A.aeval_self_charpoly
  rw [hch,map_mul,map_sub,aeval_X,aeval_C] at h
  apply Submodule.smul_mem
  apply Module.End.mem_eigenspace_iff.mpr
  exact sub_eq_zero.mp (by
    have hh := DFunLike.congr_fun h x
    rw [Module.End.mul_apply,LinearMap.sub_apply,Module.algebraMap_end_apply,
      LinearMap.zero_apply] at hh
    exact hh)

omit [FiniteDimensional ℝ V] in
lemma fixed (he : q.eval a ≠ 0) (hx : x ∈ A.eigenspace a) : proj A a q x = x := by
  rw [proj,LinearMap.smul_apply,scalar_eval (Module.End.mem_eigenspace_iff.mp hx),
    inv_smul_smul₀ he]

theorem powers (ha : a ≠ 0) (hch : A.charpoly = (X-C a)*q)
    (hr : ∀ z : ℂ, (q.map Complex.ofRealHom).IsRoot z → ‖z‖ < |a|) (x : V) :
    Tendsto (fun n : ℕ ↦ a⁻¹^n • (A^n) x) atTop (𝓝 (proj A a q x)) := by
  have he := (leading hch hr).1
  have hm := Module.End.mem_eigenspace_iff.mp (proj_mem hch x)
  have hq : q ≠ 0 := fun h ↦ he (by simp [h])
  have hk : aeval A q (x - proj A a q x) = 0 := by
    rw [map_sub,scalar_eval hm,proj,LinearMap.smul_apply,smul_inv_smul₀ he,sub_self]
  have ht := (negligible ha hq hr hk).add_const (proj A a q x)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with n
  have hd := scalar_eval hm (X^n)
  rw [map_pow,aeval_X,eval_pow,eval_X] at hd
  rw [map_sub,hd,smul_sub,inv_pow,inv_smul_smul₀ (pow_ne_zero n ha),sub_add_cancel]

end Dominant

section PrimeWord

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {L : Type*} {T : L → Action V}

omit [FiniteDimensional ℝ V] in
lemma word_power (T : L → Action V) (w : List L) (n : ℕ) (x : V) :
    product (plain T) (List.replicate n w).flatten x =
    ((product (plain T) w : Module.End ℝ V)^n) x := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,product_pair,ih,pow_succ',Module.End.mul_apply]

theorem proximal_limit {w : List L} (h : Proximal (product (plain T) w)) :
    RankOneLimit (plain T) := by
  obtain ⟨a,q,ha,hch,hr⟩ := h
  let A : Module.End ℝ V := product (plain T) w
  obtain ⟨he,z,hz,hle⟩ := leading hch hr
  let P := proj A a q
  let f : V →ₗ[ℝ] ℝ := (‖z‖^2)⁻¹ • ((innerₗ V z).comp P)
  have hs : ‖z‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  have hf : ∀ x, f x • z = P x := by
    intro x
    have hx : P x ∈ Submodule.span ℝ {z} := hle ▸ proj_mem hch x
    obtain ⟨u,hu⟩ := Submodule.mem_span_singleton.mp hx
    rw [show f x = (‖z‖^2)⁻¹ * inner ℝ z (P x) from rfl,← hu,real_inner_smul_right,
      real_inner_self_eq_norm_sq,mul_comm u,inv_mul_cancel_left₀ hs]
  have hn : f ≠ 0 := by
    intro hn
    have hm : z ∈ A.eigenspace a := hle.symm ▸ Submodule.mem_span_singleton_self z
    have heq : f z • z = z := (hf z).trans (fixed he hm)
    exact hz (by rw [hn,LinearMap.zero_apply,zero_smul] at heq; exact heq.symm)
  refine ⟨fun n ↦ (List.replicate (2*n) w).flatten,fun n ↦ a⁻¹^(2*n),f,z,
    fun n ↦ ?_,hn,hz,fun x ↦ ?_⟩
  · change 0 < a⁻¹^(2*n)
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (inv_ne_zero ha)) _
  have hm : StrictMono (fun n : ℕ ↦ 2*n) := fun i j hij ↦ by dsimp; omega
  rw [hf]
  apply ((powers ha hch hr x).comp hm.tendsto_atTop).congr'
  filter_upwards with n
  rw [word_power]
  rfl

lemma charpoly_adjoint (B : Module.End ℝ V) :
    (LinearMap.adjoint B).charpoly = B.charpoly := by
  let e := stdOrthonormalBasis ℝ V
  rw [← LinearMap.charpoly_toMatrix _ e.toBasis,LinearMap.toMatrix_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.charpoly_transpose,
    LinearMap.charpoly_toMatrix]

lemma Proximal.adjoint {B : Module.End ℝ V} (h : Proximal B) :
    Proximal (LinearMap.adjoint B) := by
  unfold Proximal
  rw [charpoly_adjoint]
  exact h

end PrimeWord

end Escape
end
