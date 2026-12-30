module
public import PriceChain.Defect

@[expose] public section

/-!
# A determinant obstruction after removing a radical

If a nonsingular odd-dimensional summand is rescaled by a nonsquare,
an arbitrary common symmetric summand cannot hide the change by
congruence. A singular common summand is allowed.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E X : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X]
    {A : Form K E} {B : Form K X} {ν : K}

lemma block_matrix {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Form K E) (B : Form K X) (u : Basis I K E) (v : Basis J K X) :
    LinearMap.BilinForm.toMatrix (u.prod v) (block A B) =
      Matrix.fromBlocks (LinearMap.BilinForm.toMatrix u A) 0 0
        (LinearMap.BilinForm.toMatrix v B) := by
  ext i j
  cases i <;> cases j <;>
    simp [LinearMap.BilinForm.toMatrix_apply, Basis.prod_apply]

lemma square_factor {m : ℕ} (hm : Odd m) {x : K} (he : x ^ 2 * ν ^ m = 1) :
    IsSquare ν := by
  obtain ⟨k,rfl⟩ := hm
  refine ⟨x * ν ^ (k+1),?_⟩
  calc
    ν = x ^ 2 * ν ^ (2*k+1) * ν := by rw [he,one_mul]
    _ = _ := by rw [pow_succ ν (2*k),Nat.mul_comm 2 k,pow_mul,pow_succ ν k]; ring

variable [FiniteDimensional K E] [FiniteDimensional K X]

lemma square_of_comparison (ha : A.Nondegenerate) (hb : B.Nondegenerate)
    (ho : Odd (finrank K E)) (f : E × X →ₗ[K] E × X)
    (hf : ∀ x y, block (ν • A) B (f x) (f y) = block A B x y) :
    IsSquare ν := by
  let u := finBasis K E
  let v := finBasis K X
  let M := LinearMap.toMatrix (u.prod v) (u.prod v) f
  let a := (LinearMap.BilinForm.toMatrix u A).det
  let b := (LinearMap.BilinForm.toMatrix v B).det
  have ha' : a ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero u).mp ha
  have hb' : b ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero v).mp hb
  have h : (block (ν • A) B).comp f f = block A B :=
    LinearMap.ext fun x => LinearMap.ext fun y => hf x y
  have ht := congrArg (fun T => (LinearMap.BilinForm.toMatrix (u.prod v) T).det) h
  rw [LinearMap.BilinForm.toMatrix_comp (u.prod v), block_matrix, block_matrix, map_smul,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul,Fintype.card_fin] at ht
  change M.det * (ν ^ finrank K E * a * b) * M.det = a * b at ht
  apply square_factor ho (x := M.det)
  apply mul_right_cancel₀ (mul_ne_zero ha' hb')
  rw [one_mul]
  exact (show M.det ^ 2 * ν ^ finrank K E * (a * b) =
    M.det * (ν ^ finrank K E * a * b) * M.det by ring).trans ht

lemma residual_complement (hs : B.IsSymm) {L : Submodule K X}
    (hc : IsCompl L (LinearMap.ker B)) :
    (B.restrict L).Nondegenerate ∧
      ∀ x y, B.restrict L (L.projectionOnto _ hc x) (L.projectionOnto _ hc y) = B x y := by
  have he (x y : X) : B (L.projection _ hc x) y = B x y := by
    have hh := LinearMap.mem_ker.mp (sub_projection_mem hc x)
    rw [map_sub,sub_eq_zero] at hh
    exact LinearMap.congr_fun hh.symm y
  constructor
  · apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    have hk : x.val ∈ LinearMap.ker B := by
      apply LinearMap.mem_ker.mpr
      refine LinearMap.ext fun y => ?_
      change B x.val y = 0
      rw [hs.eq, ← he y,hs.eq]
      exact hx (L.projectionOnto _ hc y)
    have h0 : x.val ∈ L ⊓ LinearMap.ker B := ⟨x.property,hk⟩
    rw [hc.inf_eq_bot,mem_bot] at h0
    exact Subtype.ext h0
  intro x y
  change B (L.projection _ hc x) (L.projection _ hc y) = _
  rw [he,hs.eq,he,hs.eq]

lemma square_with_auxiliary (ha : A.Nondegenerate) (hs : B.IsSymm)
    (ho : Odd (finrank K E)) (f : E × X →ₗ[K] E × X)
    (hf : ∀ x y, block (ν • A) B (f x) (f y) = block A B x y) :
    IsSquare ν := by
  obtain ⟨L,hl⟩ := (LinearMap.ker B).exists_isCompl
  obtain ⟨hb,he⟩ := residual_complement hs hl.symm
  let i := (LinearMap.id (R := K) (M := E)).prodMap L.subtype
  let p := (LinearMap.id (R := K) (M := E)).prodMap (L.projectionOnto _ hl.symm)
  refine square_of_comparison ha hb ho (p.comp (f.comp i)) (fun x y => ?_)
  change (ν • A) (f (i x)).1 (f (i y)).1 +
    B.restrict L (L.projectionOnto _ hl.symm (f (i x)).2)
      (L.projectionOnto _ hl.symm (f (i y)).2) = _
  rw [he]
  exact hf (i x) (i y)

end
end PhasePrices.Chain
