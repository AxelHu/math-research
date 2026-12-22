import CutOverlaps.StepPlaneWalk
import CutOverlaps.StepPlaneProbe

/-! Fix the physical crossing scale and then the precision of
the three continuation cylinders. All these choices precede the
choice of outer and stopped words. -/

noncomputable section
namespace CutOverlaps.Step.Plane
open Phase

structure Settings (a h η : ℝ) (D : ℕ) where
  β : ℝ
  N : ℝ
  γ : ℝ
  K : ℕ
  start : 0 < β
  early : β < 1
  short : 4*h*β ≤ η/4
  count : 4*h*2^D/(a*β)+2 ≤ N
  pos : 0 < γ
  cost : N*(2*γ) ≤ η/4
  fine : ∀ k ≥ K, 4 ≤ η/4*(2:ℝ)^k ∧ 4 ≤ γ/4*(2:ℝ)^k

theorem settings {a h η : ℝ} (pa : 0 < a) (ph : 0 < h) (pe : 0 < η) (D : ℕ) :
    Nonempty (Settings a h η D) := by
  let β := min (1/2:ℝ) (η/4/(4*h))
  have pb : 0 < β := by unfold β; positivity
  let N : ℝ := 4*h*2^D/(a*β)+2
  have pn : 0 < N := by unfold N; positivity
  let γ := η/(8*N)
  have pg : 0 < γ := by unfold γ; positivity
  let r := min (η/4) (γ/4)
  have pr : 0 < r := by unfold r; positivity
  obtain ⟨K,large⟩ := pow_unbounded_of_one_lt (4/r) (by norm_num : (1:ℝ)<2)
  refine ⟨⟨β,N,γ,K,pb,(min_le_left _ _).trans_lt (by norm_num),?_,le_rfl,pg,?_,?_⟩⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4*h)).mp (min_le_right _ _)
  · unfold γ
    apply le_of_eq
    field_simp
    norm_num
  intro k hk
  have le := large.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
  have g := (div_le_iff₀' pr).mp le
  exact ⟨g.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)),
    g.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))⟩

variable {D k : ℕ} {a h η s b : ℝ} (M : Settings a h η D)

theorem Settings.moves (pa : 0 < a) (ph : 0 < h) (ps : 0 < s)
    (lower : M.β*b ≤ 2^D*s) : 4*h*b/(a*s)+2 ≤ M.N := by
  refine le_trans (add_le_add_left ?_ _) M.count
  rw [div_le_div_iff₀ (by positivity) (mul_pos pa M.start)]
  convert mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ 4*h*a) using 1 <;> ring

theorem Settings.anchor (ph : 0 < h) (pb : 0 < b)
    (upper : s ≤ M.β*b) : 2 * (2*h*s) ≤ η/4*b := by
  have h₁ := mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ 4*h)
  have h₂ := mul_le_mul_of_nonneg_right M.short pb.le
  linarith only [h₁,h₂]

theorem Settings.tail (pb : 0 < b) (upper : s ≤ M.β*b) :
    2 * (M.γ/8*s) ≤ M.γ/4*b := by
  have sb := upper.trans (mul_le_of_le_one_left pb.le M.early.le)
  linarith only [mul_le_mul_of_nonneg_left sb M.pos.le]

end CutOverlaps.Step.Plane
