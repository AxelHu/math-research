module
public import CommutingLifts.ModularDefectNull

/-!
# Transversality follows from the divided difference at a single point
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open MvPolynomial Matrix

namespace Switch

variable {K σ V I : Type*} [Field K] [Fintype I] {a b c : I → ℕ}
    {M L L' : Space σ K V} {x y P : Pol σ K}
    (S : Switch M L L' x y P) {z : σ → K}
    {F : Frame M a} {G : Frame (M ⊓ L) b} {H : Frame (M ⊓ L ⊓ L') c}
    (B : F.Between G x) (D : G.Between H y)

include S in
theorem disjoint (hz : eval z x = 0) (hy : eval z y = 0) (hp : eval z P ≠ 0) :
    Disjoint (LinearMap.range (fiber z B.up)) (LinearMap.range (fiber z D.down)) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨u,rfl⟩ ⟨v,he⟩
  let U : I → Pol σ K := fun i => C (u i)
  let W : I → Pol σ K := fun i => C (v i)
  have ev : valAt z (B.up *ᵥ U - D.down *ᵥ W) = 0 := by
    rw [valAt_sub,valAt_mulVec,valAt_mulVec,valAt_C,valAt_C,he,sub_self]
  have eq := Frame.null_lift z ev S hz hy G
  have hf := F.contains U
  have hh := H.contains W
  rw [mulVec_sub,B.up_eq,D.down_eq,S.sub (M.smul_mem x hf) hh.1.1,S.first hf,
    smul_sub,smul_sub,smul_comm x y,smul_comm x P] at eq
  have h₁ := G.null_scalar z
    (v := x • S.T (F.F *ᵥ U)) ⟨M.smul_mem _ (S.inside hf),S.unlock _ (S.inside hf)⟩ hy
  have h₂ := G.null_scalar z (S.last hh) hz
  have val := (G.null z).sub_mem h₁ ((G.null z).add_mem eq h₂)
  rw [sub_add_cancel, sub_sub_cancel,← B.up_eq, ← mulVec_smul, G.null_iff, valAt_smul,
    valAt_mulVec, valAt_C] at val
  exact (smul_eq_zero.mp val).resolve_left hp

include S in
theorem span (hp : eval z P ≠ 0) :
    LinearMap.range (fiber z B.up) ⊔ LinearMap.range (fiber z D.down) = ⊤ := by
  apply eq_top_iff.mpr
  intro w _
  let W : I → Pol σ K := fun i => C (w i)
  have hv := G.contains W
  obtain ⟨f,hf⟩ := (F.image _).mp (S.inside hv.1)
  obtain ⟨u,hu⟩ := (H.image _).mp (S.second hv)
  have h : D.down *ᵥ u - B.up *ᵥ f = P • W := by
    apply G.regular
    rw [mulVec_sub, D.down_eq,B.up_eq,hf,hu,add_sub_cancel_right,mulVec_smul]
  have e := congrArg (valAt z) h
  rw [valAt_sub,valAt_mulVec,valAt_mulVec,valAt_smul,valAt_C] at e
  let Y := LinearMap.range (fiber z B.up) ⊔ LinearMap.range (fiber z D.down)
  have m : eval z P • w ∈ Y := by
    rw [← e]
    apply Y.sub_mem
    · exact (show LinearMap.range (fiber z D.down) ≤ Y from le_sup_right) ⟨_,rfl⟩
    · exact (show LinearMap.range (fiber z B.up) ≤ Y from le_sup_left) ⟨_,rfl⟩
  have q := Y.smul_mem (eval z P)⁻¹ m
  rwa [inv_smul_smul₀ hp] at q

include S in
theorem positive (F : Frame M a) (G : Frame (M ⊓ L) b) (H : Frame (M ⊓ L ⊓ L') c)
    (hx : x.IsHomogeneous 1) (hy : y.IsHomogeneous 1)
    (hz : eval z x = 0) (hw : eval z y = 0) (hp : eval z P ≠ 0) {t : σ}
    (ht : pderiv t x = 1) (hu : pderiv t y = 1) :
    Positive ((1+Polynomial.X)*weights b - Polynomial.X*weights a - weights c) := by
  let U := F.between G hx inf_le_left fun v h => ⟨M.smul_mem x h,S.unlock v h⟩
  let D := G.between H hy inf_le_left
    fun v h => ⟨(M ⊓ L).smul_mem y h,S.unlock' v h.1⟩
  exact (U.step hz ht).positive (D.step hw hu) (S.disjoint U D hz hw hp) (S.span U D hp)

end Switch

end ModularDefect

end
end CommutingLifts
