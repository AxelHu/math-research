import RankTwoDynamics.Evolution
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Logarithmic comparison for the mass of one leading atom.
A putative positive limit of the relative remainder would keep
the leading mass bounded away from zero and force a fixed drop
in the relative remainder, a contradiction. -/

noncomputable section

namespace LinearRate.RankTwo.Evolution

open Filter Topology

variable {m η : ℝ} {a r p : ℕ → ℝ} (E : Evolution m η a r p)

include E

theorem barrier {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ n, m-1+relative m a r n ≤ K * η * relative m a r n)
    (n : ℕ) : a 0 * Real.exp (-K * relative m a r 0) ≤ a n := by
  let q := relative m a r
  have hm : Monotone (fun i => a i * Real.exp (-K * q i)) := by
    apply monotone_nat_of_le_succ
    intro i
    let c := 1-r i+a i
    have hc : 0 < c := (E.multiplier i).1
    have hu : 1 ≤ c * Real.exp (K*(q i - q (i+1))) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hc.le)
      have h₁ := mul_le_mul_of_nonneg_right (hb i) (E.positive i).le
      have h₂ := mul_le_mul_of_nonneg_left (E.rel_loss i) hK
      have h₃ := congrArg (fun x => K*η*x) (E.rel_product i)
      unfold q c
      linarith only [h₁, h₂, h₃, E.rel_product i]
    have he : Real.exp (-K*q (i+1)) =
        Real.exp (-K*q i) * Real.exp (K*(q i-q (i+1))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [E.atom i, he]
    have hh := mul_le_mul_of_nonneg_left hu
      (mul_nonneg (E.positive i).le (Real.exp_pos (-K*q i)).le)
    unfold c at hh
    linarith only [hh]
  refine (hm (Nat.zero_le n)).trans ?_
  have he : Real.exp (-K*q n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (E.rel_nonneg n))
  exact mul_le_of_le_one_right (E.positive n).le he

theorem rel_zero : Tendsto (relative m a r) atTop (𝓝 0) := by
  obtain ⟨L, hL, ht⟩ := E.rel_limit
  rcases hL.eq_or_lt with he | hp
  · exact he.symm ▸ ht
  let q := relative m a r
  have hl (n : ℕ) : L ≤ q n :=
    le_of_tendsto ht ((eventually_ge_atTop n).mono (fun _ h => E.rel_decreasing h))
  let K := (m-1+q 0)/(η*L)
  have hη := E.gap
  have hK : 0 ≤ K := div_nonneg (add_nonneg (sub_nonneg.mpr E.number)
    (E.rel_nonneg 0)) (by positivity)
  have hb (n : ℕ) : m-1+q n ≤ K * η * q n := by
    have he : K * η * L = m-1+q 0 := by
      unfold K
      rw [mul_assoc, div_mul_cancel₀ _ (by positivity : η*L ≠ 0)]
    exact (show m-1+q n ≤ K*η*L by
      rw [he]
      exact add_le_add_right (E.rel_decreasing (Nat.zero_le n)) _).trans
        (mul_le_mul_of_nonneg_left (hl n) (by positivity))
  let A := a 0 * Real.exp (-K*q 0)
  have hA : 0 < A := mul_pos (E.positive 0) (Real.exp_pos _)
  have hd (n : ℕ) : η*(L*A) ≤ q n - q (n+1) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul (hl n) (E.barrier hK hb n) hA.le
      (E.rel_nonneg n)) hη.le).trans (E.rel_drop n)
  have hdiff : Tendsto (fun n => q n - q (n+1)) atTop (𝓝 0) := by
    simpa only [sub_self] using ht.sub (ht.comp (tendsto_add_atTop_nat 1))
  exact ((not_le.mpr (by positivity : 0 < η*(L*A))) (ge_of_tendsto' hdiff hd)).elim

theorem winner (hm : m = 1) :
    ∃ A : ℝ, 0 < A ∧ a 0 * Real.exp (-relative m a r 0 / η) ≤ A ∧
      Tendsto a atTop (𝓝 A) ∧ Tendsto r atTop (𝓝 A) := by
  obtain ⟨A, _, ha⟩ := E.atom_limit
  have hk : 0 ≤ 1 / η := div_nonneg zero_le_one E.gap.le
  have hb (n : ℕ) : m-1+relative m a r n ≤ 1 / η * η * relative m a r n := by
    rw [div_mul_cancel₀ _ E.gap.ne', hm, sub_self, zero_add, one_mul]
  have hA := ge_of_tendsto' ha (E.barrier hk hb)
  rw [show -(1 / η)*relative m a r 0 = -relative m a r 0/η by ring] at hA
  refine ⟨A, (mul_pos (E.positive 0) (Real.exp_pos _)).trans_le hA, hA, ha, ?_⟩
  have hr := ((E.rel_zero.const_add m).mul ha).congr'
    (Eventually.of_forall (fun n => (E.rel_total n).symm))
  simpa only [hm, add_zero, one_mul] using hr

end LinearRate.RankTwo.Evolution
