import CutOverlaps.PacketAxis
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! When the leading eigenvalue is repeated, reflecting inside its
eigenspace permits any prescribed leading unit vector. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer Submodule
open scoped InnerProductSpace
variable {K : Type*} [Fintype K] {m : ℕ}
variable {p : Fin m → Law (Space K)}

theorem commute_reflection {u : Space K} {b : ℝ} (h : covariance p u = b • u)
    (v : Space K) :
    reflection (ℝ ∙ u)ᗮ (covariance p v) = covariance p (reflection (ℝ ∙ u)ᗮ v) := by
  rw [reflection_orthogonal_apply,reflection_orthogonal_apply,reflection_singleton_apply,
    reflection_singleton_apply,map_neg,map_sub,map_nsmul,map_smul,h,
    ←symmetric p u v,h,real_inner_smul_left]
  rw [smul_smul]
  congr 4
  ring

theorem aligned_leading [Nonempty K] {u : Space K} (hu : Leading p u) :
    ∃ (U : Space K ≃ₗᵢ[ℝ] Space (Fin (Fintype.card K))) (r : Fin (Fintype.card K) → ℝ)
      (j : Fin (Fintype.card K)), aligned p U r ∧ (∀ l, r l ≤ r j) ∧ axis U j = u := by
  obtain ⟨V,r,hd,hr⟩ := spectral p
  let j : Fin (Fintype.card K) := ⟨0,Fintype.card_pos⟩
  have hm (l) : r l ≤ r j := hr (show j ≤ l from Nat.zero_le _)
  set v := axis V j
  have hv : ‖v‖ = 1 := axis_norm V j
  have he : covariance p v = r j • v := axis_eigen V hd j
  obtain ⟨_,a,ea,large⟩ := leading V hd j hm
  obtain ⟨hn,b,eb,hb⟩ := hu
  have xa : a = r j := by
    have nz : v ≠ 0 := by intro h; simp [h] at hv
    exact smul_left_injective ℝ nz (ea.symm.trans he)
  subst a
  have xb := le_antisymm (large u b hn eb) (hb v (r j) hv he)
  subst b
  let S := reflection (ℝ ∙ (v-u))ᗮ
  have hdiff : covariance p (v-u) = r j • (v-u) := by rw [map_sub,smul_sub,he,eb]
  refine ⟨S.trans V,r,j,?_,hm,?_⟩
  · intro x l
    change V (S (covariance p x)) l = r l * V (S x) l
    rw [commute_reflection hdiff,hd]
  change S.symm v = u
  rw [reflection_symm]
  exact reflection_sub (hv.trans hn.symm)

end CutOverlaps.Dictionary.Packet
