import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! A finite-difference proof of the differential observation in the original finite-cut argument. Changing one derivative adds a single rank-one map. At locally constant maximal rank, the kernel, and every solution for a persistently contained target column, vanish in any excluded coordinate. -/
noncomputable section
namespace MultiplicativeConvolutions.OneColumnPerturbation
open Module Set
variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
theorem kernel_vanishes (A B : U→ₗ[ℝ]V) (e : U→ₗ[ℝ]ℝ) (a : V) {t : ℝ} (ht : t≠0)
    (h : ∀ x,B x=A x+(t*e x) • a) (hout : a∉A.range) (hr : finrank ℝ B.range≤finrank ℝ A.range)
    (v : U) (hv : A v=0) : e v=0:=by
  by_contra hn
  have hne : t*e v≠0:=mul_ne_zero ht hn
  have haB : a∈B.range:=by
    refine ⟨(t*e v)⁻¹ • v,?_⟩
    rw [map_smul,h,hv,zero_add,smul_smul,inv_mul_cancel₀ hne,one_smul]
  have hle : A.range≤B.range:=by
    rintro _ ⟨u,rfl⟩
    have hb:=B.mem_range_self u
    rw [h] at hb
    simpa only [add_sub_cancel_right] using B.range.sub_mem hb (B.range.smul_mem (t*e u) haB)
  have he:=Submodule.eq_of_le_of_finrank_le hle hr
  exact hout (he ▸ haB)
theorem solution_vanishes (A B : U→ₗ[ℝ]V) (e : U→ₗ[ℝ]ℝ) (a : V) {t : ℝ} (ht : t≠0)
    (h : ∀ x,B x=A x+(t*e x) • a) (hout : a∉A.range) (hr : finrank ℝ B.range≤finrank ℝ A.range)
    (v : U) (hb : A v∈B.range) : e v=0:=by
  obtain ⟨u,hu⟩:=hb
  have hscalar : (t*e u) • a∈A.range:=by
    have he : (t*e u) • a=A v-A u:=by rw [←hu,h];abel
    rw [he];exact A.range.sub_mem (A.mem_range_self _) (A.mem_range_self _)
  have hzero : e u=0:=by
    by_contra hn
    apply hout
    simpa only [smul_smul,inv_mul_cancel₀ (mul_ne_zero ht hn),one_smul] using A.range.smul_mem (t*e u)⁻¹ hscalar
  rw [h,hzero,mul_zero,zero_smul,add_zero] at hu
  have hk:=kernel_vanishes A B e a ht h hout hr (v-u) (by rw [map_sub,hu,sub_self])
  simpa only [map_sub,hzero,sub_zero] using hk
end MultiplicativeConvolutions.OneColumnPerturbation
