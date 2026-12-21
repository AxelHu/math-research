import CutOverlaps.GrowthSpaces

/-! Even exponential degree growth is small enough for the
unrestricted height test. The height is already a logarithm. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Growth
open Components Geometric

theorem index (k m : ℕ) :
    ∃ a : ℕ, 0 < a ∧ ∀ n : ℕ, 1 ≤ n →
      1+(k+1)*((m+1)^n+(m+1)^n) ≤ 2^((a+3)*n) := by
  let K := 1+2*(k+1)
  let a := K*(m+1)
  have base : 1 ≤ K := by unfold K; omega
  have big : 0 < a := Nat.mul_pos base (Nat.succ_pos _)
  refine ⟨a,big,fun n hn => ?_⟩
  have one : 1 ≤ (m+1)^n := one_le_pow₀ (by omega : 1 ≤ m+1)
  have cost : K ≤ K^n := by
    simpa only [pow_one] using Nat.pow_le_pow_right base hn
  calc
    _ ≤ K*(m+1)^n := by unfold K; linarith only [one]
    _ ≤ K^n*(m+1)^n := Nat.mul_le_mul_right _ cost
    _ = a^n := (mul_pow K (m+1) n).symm
    _ ≤ (2^(a+3))^n := Nat.pow_le_pow_left
      (a.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))) _
    _ = _ := (pow_mul _ _ _).symm

theorem logarithm {x y : ℝ} {s : ℕ} (px : 0 < x) (py : 0 < y)
    (le : x ≤ (2:ℝ)^s*y) : height x y ≤ 1+(s:ℝ) := by
  have h := Real.log_le_log (div_pos px py) ((div_le_iff₀ py).mpr le)
  rw [height,add_le_add_iff_left,div_le_iff₀ log_two_pos]
  rwa [Real.log_pow] at h

variable {A : Type*} [Finite A] [Nonempty A] {g : A → ℂ → ℂ} {I J : Set ℂ}
    [CompactSpace I] [CompactSpace J]

theorem height_growth (r : RegularSystem g I J) (live : I.Nonempty)
    (letters : Quotients g J) : HeightGrowth r := by
  obtain ⟨k,m,all⟩ := comparison r live letters
  obtain ⟨a,pa,enough⟩ := index k m
  refine ⟨a,pa,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro u v positive
  have outer := positive.trans_le (inner_le_outer r.extension n u v)
  refine (logarithm outer positive (all n u v)).trans ?_
  rw [magnitude]
  exact_mod_cast enough n hn

end CutOverlaps.Growth
