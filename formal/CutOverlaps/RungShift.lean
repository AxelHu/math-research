import CutOverlaps.RungLast

/-! A close pair lies in one absolute shifted cell even
if the chosen relative grid is arbitrarily rotated. -/

noncomputable section
open Set
namespace CutOverlaps.Dictionary.Transfer

variable {K : Type*} [Fintype K]

theorem together (x y : EuclideanSpace ℝ K) (t : ℕ) (near : dist x y ≤ Narrow.size t) :
    ∃ θ : K → Fin 3, ((Dyadic.euclidean K).three θ).cell t x =
      ((Dyadic.euclidean K).three θ).cell t y := by
  have all (k : K) : x k ∈ Icc (min (x k) (y k)) (min (x k) (y k)+Narrow.size t) ∧
      y k ∈ Icc (min (x k) (y k)) (min (x k) (y k)+Narrow.size t) := by
    have d := (PiLp.dist_apply_le x y k).trans near
    rw [Real.dist_eq] at d
    obtain ⟨l,h⟩ := abs_le.mp d
    rcases le_total (x k) (y k) with xy|yx
    · rw [min_eq_left xy]
      exact ⟨⟨le_rfl,by linarith⟩,⟨xy,by linarith⟩⟩
    rw [min_eq_right yx]
    exact ⟨⟨yx,by linarith⟩,⟨le_rfl,by linarith⟩⟩
  choose θ h using fun k => Narrow.common t (min (x k) (y k))
  exact ⟨θ,funext fun k => h k _ (all k).1 _ (all k).2⟩

end CutOverlaps.Dictionary.Transfer
