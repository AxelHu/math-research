module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Ring

/-!
# Even rank by splitting off two variables
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Given two linear equations on a larger kernel, adding them with
independent restrictions cuts the dimension by two. -/
private lemma cut_two [FiniteDimensional K V] (B C : V →ₗ[K] V →ₗ[K] K)
    (p : V →ₗ[K] K × K) (h : B.ker = p.ker ⊓ C.ker)
    (hs : Function.Surjective (p.domRestrict C.ker)) :
    finrank K B.range = finrank K C.range + 2 := by
  have he : (p.domRestrict C.ker).ker = B.ker.comap C.ker.subtype := by
    rw [LinearMap.ker_domRestrict,h]
    ext z
    simp
  have hl : B.ker ≤ C.ker := by rw [h]; exact inf_le_right
  have hk := (Submodule.comapSubtypeEquivOfLe hl).finrank_eq
  have hq := (p.domRestrict C.ker).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,he,hk,finrank_top,finrank_prod,finrank_self] at hq
  have hb := B.finrank_range_add_finrank_ker
  have hc := C.finrank_range_add_finrank_ker
  omega

variable [CharP K 2]

private lemma symmetric (B : V →ₗ[K] V →ₗ[K] K) (h : ∀ u, B u u = 0)
    (x y : V) : B x y = B y x := by
  have hd := h (x+y)
  simp only [map_add,LinearMap.add_apply,h,zero_add,add_zero] at hd
  rw [add_comm] at hd
  exact (CharTwo.neg_eq _).symm.trans (neg_eq_iff_add_eq_zero.mpr hd)

private def removePlane (B : V →ₗ[K] V →ₗ[K] K) (x y : V) :=
  B + (B x).smulRight (B y) + (B y).smulRight (B x)

omit [CharP K 2] in
private lemma remove_apply (B : V →ₗ[K] V →ₗ[K] K) (x y v : V) :
    removePlane B x y v = B v + B x v • B y + B y v • B x := rfl

private lemma remove_alt (B : V →ₗ[K] V →ₗ[K] K) (x y : V) (h : ∀ u, B u u = 0) :
    ∀ z, removePlane B x y z z = 0 := by
  intro z
  simp only [remove_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,h,zero_add]
  rw [mul_comm,CharTwo.add_self_eq_zero]

private lemma remove_count [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] K) (x y : V)
    (h : ∀ u, B u u = 0) (hn : B x y = 1) :
    finrank K B.range = finrank K (removePlane B x y).range + 2 := by
  have hs := symmetric B h
  have hr : B y x = 1 := by rw [hs,hn]
  let p := (B x).prod (B y)
  apply cut_two B (removePlane B x y) p
  · ext z
    rw [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.mem_ker]
    change B z = 0 ↔ (B x z, B y z) = (0,0) ∧ _
    constructor
    · intro hz
      rw [remove_apply,hs x z,hs y z,hz]
      simp
    · rintro ⟨hz,he⟩
      obtain ⟨hx,hy⟩ := Prod.mk.inj hz
      simpa [remove_apply,hx,hy] using he
  · have hc : x ∈ (removePlane B x y).ker := by
      rw [LinearMap.mem_ker,remove_apply,h,hr,zero_smul,one_smul,add_zero]
      ext v
      exact CharTwo.add_self_eq_zero _
    have hd : y ∈ (removePlane B x y).ker := by
      rw [LinearMap.mem_ker,remove_apply,h,hn,zero_smul,one_smul,add_zero]
      ext v
      exact CharTwo.add_self_eq_zero _
    rintro ⟨a,b⟩
    refine ⟨⟨a • y + b • x, Submodule.add_mem _ (Submodule.smul_mem _ a hd)
      (Submodule.smul_mem _ b hc)⟩,?_⟩
    change (B x (a • y + b • x),B y (a • y + b • x)) = _
    simp [h,hn,hr]

/-- The rank of an alternating bilinear form in characteristic two is
even, with no condition on its radical. -/
theorem even_rank [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] K)
    (h : ∀ u, B u u = 0) : Even (finrank K B.range) := by
  suffices ∀ n, ∀ F : V →ₗ[K] V →ₗ[K] K, (∀ u, F u u = 0) →
      finrank K F.range = n → Even n from this _ B h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F ha hn
    by_cases ht : ∀ x y, F x y = 0
    · have hz : F = 0 := by ext x y; exact ht x y
      rw [← hn,LinearMap.range_eq_bot.mpr hz,finrank_bot]
      exact ⟨0,rfl⟩
    push Not at ht
    obtain ⟨x,z,hz⟩ := ht
    let y := (F x z)⁻¹ • z
    have hy : F x y = 1 := by
      simp [y,hz]
    have hd := remove_count F x y ha hy
    have hs := ih _ (by omega : finrank K (removePlane F x y).range < n)
      _ (remove_alt F x y ha) rfl
    rw [← hn,hd]
    exact hs.add ⟨1,rfl⟩

end Jets

end
end CommutingLifts
