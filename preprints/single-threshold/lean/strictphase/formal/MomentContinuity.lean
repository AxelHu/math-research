import CouplingPoisson

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {d : S → S → ℝ} {e : ℕ → ℝ} (h : P.Coupling d e)

theorem square_osc {s t K : ℝ} (hs : |s| ≤ K) (ht : |t| ≤ K) :
    |s^2-t^2| ≤ (2*K)*|s-t| := by
  rw [sq_sub_sq, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (abs_add_le s t).trans (by linarith)

include h

theorem Coupling.second_lip {g : S → I → ℝ} {C G : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (bg : ∀ s i, |g s i| ≤ G)
    (lip : ∀ x y i, |g x i-g y i| ≤ C*d x y)
    (h₁ : P.Decays (P.drift g)) :
    ∃ K, 0 ≤ K ∧ ∀ s t, |P.second g s - P.second g t| ≤ K*d s t := by
  obtain ⟨D,hD,hψ⟩ := h₁.bound
  obtain ⟨A,hA,hL⟩ := h.poisson_lip hC (h.lip_drift lip) h₁
  let B := G+D+D
  have hB : 0 ≤ B := by unfold B; positivity
  have be := h.pos 1
  refine ⟨2*B * (C+A+A*e 1), by positivity, fun x y => ?_⟩
  let r := fun i => d (P.move x i) (P.move y i)
  have hr : ∑ i, P.p x i * r i ≤ e 1 * d x y := h.contract 1 x y
  let z := P.poisson (P.drift g)
  have one (i : I) :
      |P.corrected g x i - P.corrected g y i| ≤ (C+A)*d x y + A*r i := by
    have hy := abs_le.mp (hL x y)
    have hz : |z (P.move x i) - z (P.move y i)| ≤ A*r i := hL _ _
    obtain ⟨h1,h2⟩ := abs_le.mp hz
    obtain ⟨h3,h4⟩ := abs_le.mp (lip x y i)
    unfold corrected increment
    unfold z at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have h' (i : I) :
      |(P.corrected g x i)^2 - (P.corrected g y i)^2| ≤
        2*B * ((C+A)*d x y + A*r i) := by
    have b := P.corrected_bound g bg hψ
    exact (square_osc (b x i) (b y i)).trans
      (mul_le_mul_of_nonneg_left (one i) (by positivity))
  apply (P.step_compare h.common x y (fun s i => (P.corrected g s i)^2) _ h').trans
  calc
    _ = 2*B * ((C+A)*d x y + A*∑ i, P.p x i * r i) := by
      rw [show (C+A)*d x y + A*∑ i, P.p x i * r i =
          ∑ i, P.p x i * ((C+A)*d x y + A*r i) by
        simp only [mul_add, sum_add_distrib, ← sum_mul, P.total, one_mul]
        rw [mul_sum]
        exact congrArg ((C+A)*d x y + ·)
          (sum_congr rfl fun _ _ => mul_left_comm _ _ _)]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ 2*B * ((C+A)*d x y + A*(e 1*d x y)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hr hA)) (by positivity)
    _ = _ := by ring

end Chain
end FlagRecovery.Barrier
