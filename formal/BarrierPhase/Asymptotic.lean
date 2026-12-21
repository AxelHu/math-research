import BarrierPhase.LowerConstant
import BarrierPhase.Upper

/-!
# The bounded logarithmic error for every sufficiently small drift
-/

namespace BarrierPhase.Family

open Real Filter

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (F : Family Ω ι)

theorem two_sided :
    ∃ k K η : ℝ, 0 < k ∧ 0 < K ∧ 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      k*exp (-√(F.step.C/δ)) ≤ F.survival δ 0 ∧
      F.survival δ 0 ≤ K*exp (-√(F.step.C/δ)) := by
  obtain ⟨k,hk,hl⟩ := F.eventual_lower
  obtain ⟨K,hK,hu⟩ := F.eventual_upper
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hl.and hu)
  let M := |R|+1
  have hm : 0 < M := by unfold M; positivity
  have hc := F.step.C_pos
  refine ⟨k,K,F.step.C/M^2,hk,hK,by positivity,?_⟩
  intro δ hδ hδ'
  have hy : 0 < F.step.C/δ := by positivity
  have h : R ≤ √(F.step.C/δ) := by
    have ht : R ≤ M := by unfold M; linarith [le_abs_self R]
    apply ht.trans ((Real.le_sqrt hm.le hy.le).mpr _)
    rw [le_div_iff₀ hδ]
    linarith [(lt_div_iff₀ (show 0 < M^2 by positivity)).mp hδ']
  have hs := hR _ h
  have hd : drift F.step.C (√(F.step.C/δ)) = δ := by
    rw [drift,sq_sqrt hy.le]
    field_simp
  rwa [hd] at hs

theorem bounded_error :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      0 < F.survival δ 0 ∧ |log (F.survival δ 0) + √(F.step.C/δ)| ≤ A := by
  obtain ⟨k,K,η,hk,hK,hη,hs⟩ := F.two_sided
  refine ⟨|log k|+|log K|+1,η,by positivity,hη,?_⟩
  intro δ hδ hδ'
  obtain ⟨ha,hb⟩ := hs δ hδ hδ'
  have hp : 0 < F.survival δ 0 := (mul_pos hk (exp_pos _)).trans_le ha
  have hl := log_le_log (mul_pos hk (exp_pos _)) ha
  have hu := log_le_log hp hb
  rw [log_mul hk.ne' (exp_pos _).ne',log_exp] at hl
  rw [log_mul hK.ne' (exp_pos _).ne',log_exp] at hu
  refine ⟨hp,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [neg_le_abs (log k),abs_nonneg (log K)]
  · linarith [le_abs_self (log K),abs_nonneg (log k)]

end

end BarrierPhase.Family
