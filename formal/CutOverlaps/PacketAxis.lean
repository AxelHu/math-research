import CutOverlaps.PacketWindow

/-! A unit vector attaining the largest eigenvalue and the exact
coordinate formula for projection to its perpendicular space. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer
variable {K I : Type*} [Fintype K] [Fintype I] {m : ℕ}
variable {p : Fin m → Law (Space K)} (U : Space K ≃ₗᵢ[ℝ] Space I)

def project (u x : Space K) := x - ⟪u,x⟫ • u

def axis (j : I) : Space K := U.symm (EuclideanSpace.single j 1)

theorem axis_norm (j : I) : ‖axis U j‖ = 1 := by
  simp [axis]

theorem axis_coord (j : I) (x : Space K) : ⟪axis U j,x⟫ = U x j := by
  rw [←U.inner_map_map,axis,U.apply_symm_apply]
  simpa only [map_one,one_mul] using EuclideanSpace.inner_single_left j (1:ℝ) (U x)

theorem project_read (j : I) (x : Space K) :
    (U (project (axis U j) x)).ofLp = shade j (U x) := by
  rw [project,axis_coord,map_sub,map_smul,axis,U.apply_symm_apply]
  funext l
  by_cases e : l = j
  · subst l
    simp [shade]
  simp [shade,e]

theorem axis_eigen {r : I → ℝ} (hd : aligned p U r) (j : I) :
    covariance p (axis U j) = r j • axis U j := by
  apply U.injective
  rw [map_smul]
  ext l
  rw [hd,axis,U.apply_symm_apply]
  by_cases e : l = j
  · subst l
    simp
  simp [e]

def Leading (p : Fin m → Law (Space K)) (u : Space K) :=
  ‖u‖ = 1 ∧ ∃ r : ℝ, covariance p u = r • u ∧
    ∀ (v : Space K) (b : ℝ), ‖v‖ = 1 → covariance p v = b • v → b ≤ r

theorem leading {r : I → ℝ} (hd : aligned p U r) (j : I)
    (maximal : ∀ l, r l ≤ r j) : Leading p (axis U j) := by
  refine ⟨axis_norm U j,r j,axis_eigen U hd j,?_⟩
  intro v b hv e
  have ex : ∃ l, U v l ≠ 0 := by
    by_contra! h
    have z : U v = 0 := by ext l; exact h l
    have t : ‖U v‖ = 1 := (U.norm_map v).trans hv
    simp [z] at t
  obtain ⟨l,hl⟩ := ex
  have a := hd v l
  rw [e,map_smul,PiLp.smul_apply,smul_eq_mul] at a
  exact (mul_right_cancel₀ hl a).trans_le (maximal l)

theorem exists_leading [Nonempty K] (p : Fin m → Law (Space K)) :
    ∃ u, Leading p u := by
  obtain ⟨V,r,hd,hr⟩ := spectral p
  let j : Fin (Fintype.card K) := ⟨0,Fintype.card_pos⟩
  exact ⟨axis V j,leading V hd j fun l => hr (show j ≤ l from Nat.zero_le _)⟩

end CutOverlaps.Dictionary.Packet
