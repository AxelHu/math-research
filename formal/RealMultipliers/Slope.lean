import RealMultipliers.LogGap

/-! The exact slope of an almost additive real sequence. The proof compares
two decompositions of mn and does not enlarge the defect constant. -/
noncomputable section
open Filter Set Topology
namespace RealMultipliers

def DefectBound (f : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ n m, |f (n+m) - (f n + f m)| ≤ B

namespace DefectBound
variable {f : ℕ → ℝ} {B : ℝ} (H : DefectBound f B)
include H

theorem multiple (n : ℕ) {k : ℕ} (hk : 0 < k) :
    k * (f n - B) ≤ f (k*n) ∧ f (k*n) ≤ k * (f n + B) := by
  have hB := (abs_nonneg _).trans (H 0 0)
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      simp only [Nat.cast_succ, Nat.cast_zero, zero_add, one_mul]
      constructor <;> linarith
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := abs_le.mp (H (k*n) n)
    rw [Nat.succ_mul, Nat.cast_succ]
    constructor <;> linarith

theorem compare {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (f n - B) / n ≤ (f m + B) / m := by
  have h₁ := (H.multiple n hm).1
  have h₂ := (H.multiple m hn).2
  rw [Nat.mul_comm] at h₂
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem slope :
    ∃ s : ℝ, (∀ n : ℕ, |f n - n*s| ≤ B) ∧
      Tendsto (fun n : ℕ => f n / n) atTop (𝓝 s) := by
  let E : Set ℝ := {a | ∃ n : ℕ, 0 < n ∧ a = (f n - B) / n}
  have hbound : ∀ m : ℕ, 0 < m → ∀ a ∈ E, a ≤ (f m + B) / m := by
    rintro m hm _ ⟨n, hn, rfl⟩
    exact H.compare hn hm
  have hb : BddAbove E := ⟨_, hbound 1 Nat.one_pos⟩
  have hn : E.Nonempty := ⟨_, 1, Nat.one_pos, rfl⟩
  let s := sSup E
  have hclose : ∀ n : ℕ, |f n - n*s| ≤ B := by
    intro n
    by_cases hz : n = 0
    · subst n
      have h := abs_le.mp (H 0 0)
      simp only [Nat.zero_add] at h
      rw [Nat.cast_zero, zero_mul, sub_zero, abs_le]
      constructor <;> linarith
    have hpos : 0 < n := Nat.pos_of_ne_zero hz
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hpos
    have h1 : (f n - B) / n ≤ s := le_csSup hb ⟨n, hpos, rfl⟩
    have h2 : s ≤ (f n + B) / n := csSup_le hn (hbound _ hpos)
    rw [div_le_iff₀ hn'] at h1
    rw [le_div_iff₀ hn'] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨s, hclose, ?_⟩
  have ht : Tendsto (fun n : ℕ => B / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn'
  rw [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (hclose n) hpos.le

end DefectBound
end RealMultipliers
