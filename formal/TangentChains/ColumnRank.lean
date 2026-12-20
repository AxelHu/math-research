import TangentChains.PositivePivots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Independent columns, with one extra dimension forced by failure
of domination. The zero set need not be a face. -/

noncomputable section
namespace TangentChains.Reduction

open scoped Classical

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {K Z : Set E} {R : E → ℝ} {h : E →ₗ[ℝ] ℝ}

def UnboundedRatio (K : Set E) (R : E → ℝ) (h : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∃ x ∈ K, c * R x < h x

variable [Fintype ι] {F : ι → E →ₗ[ℝ] ℝ} {z : ι → E}

def Columns (F : ι → E →ₗ[ℝ] ℝ) (z : ι → E) : Prop :=
  ∀ i j, F j (z i) = if i = j then 1 else 0

theorem Columns.eval (he : Columns F z) (a : ι → ℝ) (i : ι) :
    F i (∑ j, a j • z j) = a i := by
  rw [map_sum,Finset.sum_eq_single i]
  · rw [map_smul,he,if_pos rfl,smul_eq_mul,mul_one]
  · intro j _ hj
    rw [map_smul,he,if_neg hj,smul_zero]
  simp

theorem Columns.surjective (he : Columns F z) :
    Function.Surjective (LinearMap.pi F) := by
  intro a
  exact ⟨∑ j, a j • z j,funext (he.eval a)⟩

theorem Columns.rank [FiniteDimensional ℝ E] (he : Columns F z)
    (hu : UnboundedRatio K R h) (ha : ∀ x ∈ Z, h x = 0)
    (hz : ∀ x ∈ Z, ∀ i, F i x = 0)
    (hb : ∀ x ∈ K, ∀ i, F i x * h (z i) ≤ |h (z i)| * R x) :
    Fintype.card ι + Module.finrank ℝ (Submodule.span ℝ Z) < Module.finrank ℝ E := by
  let q := LinearMap.pi F
  have hk : Submodule.span ℝ Z ≤ q.ker := Submodule.span_le.mpr fun x hx =>
    LinearMap.mem_ker.mpr (funext (hz x hx))
  have hn : ¬q.ker ≤ h.ker := by
    intro hsub
    obtain ⟨x,hx,hh⟩ := hu (∑ i, |h (z i)|) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    let w := ∑ i, F i x • z i
    have hm : x - w ∈ q.ker := by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      funext i
      exact (he.eval (fun j => F j x) i).symm
    have hv := LinearMap.mem_ker.mp (hsub hm)
    simp only [map_sub,w,map_sum,map_smul,smul_eq_mul] at hv
    rw [sub_eq_zero.mp hv,Finset.sum_mul] at hh
    exact hh.not_ge (Finset.sum_le_sum fun i _ => hb x hx i)
  have hlt : Submodule.span ℝ Z < q.ker :=
    lt_of_le_not_ge hk fun hle => hn (hle.trans (Submodule.span_le.mpr fun x hx =>
      LinearMap.mem_ker.mpr (ha x hx)))
  have heq := LinearMap.finrank_range_add_finrank_ker q
  rw [LinearMap.range_eq_top.mpr he.surjective,finrank_top,Module.finrank_pi] at heq
  rw [← heq]
  exact Nat.add_lt_add_left (Submodule.finrank_lt_finrank_of_lt hlt) _

end TangentChains.Reduction
