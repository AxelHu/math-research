import CutOverlaps.HistoryGuardCubic

/-! All guard thresholds at a common row length, uniformly for every
real x at least n. -/

noncomputable section
open Set Filter Topology DistinctPressure DistinctPressure.PacketGain
namespace CutOverlaps.History.Trial
open Components Phase

open GuardPower

theorem guard_sizes (P ζ : ℝ) (hp : 1 ≤ P) (hz : 0 < ζ) (R C D J M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, n ≤ x →
      let k := ⌈x^2⌉₊
      let m := R*n*k
      ∃ u : ℕ, 0 < u ∧
        k*tolerance (Scale.resolution x) ≤ period (C*(D*m+J)) ∧
        2*period u ≤ (P^n)⁻¹ * tolerance (Scale.resolution (2*x)) ∧
        tolerance (Scale.resolution ((2+ζ)*x)) ≤
          period (D*m+(C*(D*m+1)*(M*(C*(D*m+1)*(D*m+u)))+1)) := by
  obtain ⟨p,old⟩ := exists_nat_ge P
  let a := D*R
  filter_upwards [scales hz (1+C*(a+J)) (fee a C M p)] with n h
  intro x hx k m
  obtain ⟨pos,first,small,large,left,right⟩ := h x hx
  let r := n*k
  have eq : D*m = a*r := by unfold a m r; ring
  rw [eq]
  refine ⟨index p n (Scale.resolution (2*x)),Nat.succ_pos _,?_,fine hp old,?_⟩
  · apply GuardPower.coarse
    apply le_trans _ left
    exact_mod_cast early pos small
  · apply tolerance_anti
    rw [add_mul,LongRow.resolution_step,mul_comm (Scale.resolution (2*x))]
    exact (raw pos first large).trans (mul_le_mul_of_nonneg_right right
      (Scale.resolution_pos _).le)

end CutOverlaps.History.Trial
