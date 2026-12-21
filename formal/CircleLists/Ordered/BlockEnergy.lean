import CircleLists.Ordered.Quarter

/-! The bound applies to each summand used in the localization step at its own scale. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped Matrix.Norms.L2Operator

variable {Z I : Type*} [Fintype Z] [DecidableEq Z] [Fintype I]

omit [DecidableEq Z] in
theorem gram_right (W : Matrix Z Z ℂ) {G : Matrix Z Z ℂ}
    (hW : W.IsHermitian) (hG : G.IsHermitian) :
    gram (W * G) = W * (G * G) * W := by
  rw [gram_mul,gram,hG.eq,hW.eq]

theorem gram_total {G : I → Matrix Z Z ℂ} (h : ∀ i, (G i).IsHermitian) :
    (∑ i, gram (resolvent (squares G) * G i)) =
    resolvent (squares G) - resolvent (squares G) * resolvent (squares G) := by
  have hB := squares_psd h
  have hW := (Resolvent.inverse_pos hB).isHermitian
  rw [←Resolvent.energy hB]
  apply Eq.trans (sum_congr rfl (fun i _ => gram_right _ hW (h i)))
  rw [←Matrix.sum_mul,←Matrix.mul_sum]
  rfl

theorem gram_quarter {G : I → Matrix Z Z ℂ} (h : ∀ i, (G i).IsHermitian) :
    (∑ i, gram (resolvent (squares G) * G i)) ≤ (1/4 : ℝ) • (1 : Matrix Z Z ℂ) := by
  rw [gram_total h,←Resolvent.energy (squares_psd h)]
  exact quarter (squares_psd h)

namespace Scales

omit [DecidableEq Z] in
theorem term_le {G : I → Matrix Z Z ℂ} (h : ∀ i, (G i).IsHermitian)
    (d : I → ℕ) {i : I} {k : ℕ} (hi : d i < k) :
    G i * G i ≤ before d G k := by
  apply single_le_sum (s:=univ.filter (fun i => d i < k))
    (f:=fun i => G i * G i) (fun j _ => (squared_psd (h j)).nonneg)
  exact mem_filter.mpr ⟨mem_univ _,hi⟩

theorem term_gram {G : I → Matrix Z Z ℂ} (h : ∀ i, (G i).IsHermitian)
    (d : I → ℕ) {i : I} {k : ℕ} (hi : d i < k) :
    gram (stage d G k * G i) ≤ (1/4:ℝ) • (1 : Matrix Z Z ℂ) := by
  have hW := (stage_pos d h k).isHermitian
  have hh := congruence (term_le h d hi) (stage d G k)
  rw [hW.eq] at hh
  rw [gram_right _ hW (h i)]
  exact hh.trans (quarter (before_psd d h k))

theorem term_norm {G : I → Matrix Z Z ℂ} (h : ∀ i, (G i).IsHermitian)
    (d : I → ℕ) {i : I} {k : ℕ} (hi : d i < k) :
    ‖stage d G k * G i‖ ≤ 1/2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [show (1/2:ℝ)^2=1/4 by norm_num]
  exact norm_square_le (by norm_num) (term_gram h d hi)

end Scales

end CircleLists.Ordered
