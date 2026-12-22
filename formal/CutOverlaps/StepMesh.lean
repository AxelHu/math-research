import CutOverlaps.StepMargins

/-! At an actual first crossing the normalized and rounded
separation lies in the required window. -/

noncomputable section
namespace CutOverlaps.Step.Margins
open Phase GroupGain TestGeometry

variable {a b η : ℝ} {D L u : ℕ} (M : Margins a b η D)
    {s z₀ z₁ : ℝ}

theorem rescale (hu : u ≤ L) : period u / period L = (2:ℝ)^(L-u) := by
  rw [div_eq_iff (period_pos L).ne',expand_period (Nat.sub_le L u),Nat.sub_sub_self hu]

theorem position (pa : 0 < a) (pb : 0 < b) (hu : u ≤ L) (hk : M.K ≤ L-u)
    (low : M.β * period u ≤ 2^D * s) (high : s ≤ M.β * period u)
    (lo : a*s ≤ |z₁-z₀|) (hi : |z₁-z₀| ≤ b*s) :
    M.α * ((2^(L-u) : ℕ):ℝ) ≤ |(bin L z₁:ℝ)-bin L z₀| ∧
      |(bin L z₁:ℝ)-bin L z₀| ≤ η/2 * ((2^(L-u) : ℕ):ℝ) := by
  have left : 2*M.α * period u ≤ |z₁-z₀| := by
    refine le_trans ?_ lo
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^D)
    calc
      _ = (2*M.α*2^D) * period u := by ring
      _ ≤ (a*M.β) * period u := mul_le_mul_of_nonneg_right M.reach (period_pos _).le
      _ ≤ _ := by
        rw [mul_assoc, mul_assoc a s, mul_comm s]
        exact mul_le_mul_of_nonneg_left low pa.le
  have right : |z₁-z₀| ≤ η/4 * period u :=
    hi.trans (((mul_le_mul_of_nonneg_left high pb.le).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right M.short (period_pos _).le))
  have A := div_le_div_of_nonneg_right left (period_pos L).le
  have B := div_le_div_of_nonneg_right right (period_pos L).le
  rw [mul_div_assoc,rescale hu] at A
  rw [mul_div_assoc,rescale hu] at B
  obtain ⟨ha,hb,_⟩ := M.fine _ hk
  obtain ⟨h,k⟩ := rounded L z₁ z₀
  push_cast
  constructor
  · linarith only [ha,A,k]
  · linarith only [hb,B,h]

theorem perturb (hu : u ≤ L) (hk : M.K ≤ L-u) (high : s ≤ M.β * period u)
    {z z' : ℝ} (near : |z'-z| ≤ M.ξ*s) :
    |(bin L z':ℝ) - bin L z| ≤ η*M.α/16 * ((2^(L-u) : ℕ):ℝ) := by
  have right : |z'-z| ≤ η*M.α/32 * period u :=
    near.trans (((mul_le_mul_of_nonneg_left high M.fresh.le).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right M.small (period_pos _).le))
  have B := div_le_div_of_nonneg_right right (period_pos L).le
  rw [mul_div_assoc,rescale hu] at B
  have fine := (M.fine _ hk).2.2
  have h := (rounded L z' z).1
  push_cast
  linarith only [fine,B,h]

end CutOverlaps.Step.Margins
