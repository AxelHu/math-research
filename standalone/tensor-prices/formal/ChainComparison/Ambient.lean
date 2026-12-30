module
public import ChainComparison.Uniserial
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Extending all chain maps to ambient matrices
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Local
variable {R k I J : Type*} [CommRing R] [Field k] {n : ℕ}

namespace Data

variable (D : Data R k n)

lemma ann_smul {i j : ℕ} (hij : i+j = n+1) (x : I → R) :
    D.π ^ i • x = 0 ↔ ∃ y, x = D.π ^ j • y := by
  constructor
  · intro h
    choose y hy using fun l => (D.annihilator hij (x l)).mp (congrFun h l)
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    rw [smul_smul,← pow_add,hij,D.nil,zero_smul]

include D in
/-- The test of Baer for a free module, without any finiteness
or cardinality hypotheses on the residue field. -/
theorem baer : Module.Baer R (I → R) := by
  intro A g
  obtain ⟨i,hi,ha,hb⟩ := D.gen A
  let v : A := ⟨D.π ^ i,ha⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
  have he : j+i = n+1 := (Nat.add_comm j i).trans hj.symm
  have hv : D.π ^ j • v = 0 := by
    apply Subtype.ext
    change D.π ^ j * D.π ^ i = 0
    rw [← pow_add,he,D.nil]
  obtain ⟨w,hw⟩ := (D.ann_smul he (g v)).mp (by rw [← map_smul,hv,map_zero])
  refine ⟨LinearMap.toSpanSingleton R _ w,?_⟩
  intro x hx
  obtain ⟨b,rfl⟩ := hb x hx
  have he' : (⟨D.π ^ i * b,hx⟩ : A) = b • v := Subtype.ext (mul_comm _ _)
  rw [he',map_smul,hw]
  change (D.π ^ i * b) • w = b • D.π ^ i • w
  rw [mul_comm,mul_smul]

include D in
theorem ambient {M : Type*} [AddCommGroup M] [Module R M]
    {N : Type*} [AddCommGroup N] [Module R N]
    (i : M →ₗ[R] N) (hi : Function.Injective i) (g : M →ₗ[R] (I → R)) :
    ∃ A : N →ₗ[R] (I → R), ∀ x, A (i x) = g x := by
  obtain ⟨A,h⟩ := D.baer.extension_property i hi g
  exact ⟨A,fun x => DFunLike.congr_fun h x⟩

end Data

end Local

end
end PhasePrices.ChainComparison
