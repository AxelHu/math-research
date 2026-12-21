import CommonExtrema.Comparison

/-!
# Spending the mismatch at one fixed height

The moving two-part envelope can be replaced by a single cutoff
computed on the critical profile. This preserves the exact threshold.
-/

open Finset
noncomputable section

namespace CommonExtrema

def mismatch (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 - (1 - total y n)^2 - area y n

def charged (V : ℝ) (y : ℕ → ℝ) (n : ℕ) (R : ℝ) : Prop :=
  total y n - area y n ≤
    area y n + (R - 1) * (V - mismatch y n) + V / R

theorem calibrated_mismatch {n : ℕ} (hn : 0 < n) :
    critical n - mismatch (criticalMass n) n = area (criticalMass n) n := by
  have hh := Real.sq_sqrt (show 0 ≤ 1 - critical n by linarith [critical_lt_quarter hn])
  have he : 1 - total (criticalMass n) n = Real.sqrt (1 - critical n) := by
    linarith [critical_total hn]
  rw [mismatch, he, hh]
  ring

theorem cutoff_exists {n : ℕ} (hn : 0 < n) :
    ∃ R : ℝ, 1 ≤ R ∧
    total (criticalMass n) n - area (criticalMass n) n =
      area (criticalMass n) n + (R-1) * area (criticalMass n) n + critical n / R := by
  let x := criticalMass n
  let H := height (rate n) n
  have hR := (rate_spec hn).1
  have hpos : 0 < rate n := by linarith [hR.1]
  have hH2 : H^2 = area x n := height_sq _ _
  have hH0 : 0 < H := by
    have hs : (x 0)^2 ≤ area x n :=
      Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_range.mpr hn)
    have h0 : 0 ≤ H := height_nonneg _ _
    have hx0 : 0 < x 0 := criticalMass_pos hn 0
    nlinarith
  have hx : total x n < 1/4 := critical_total_lt hn
  have hts : 0 ≤ total x n :=
    Finset.sum_nonneg (fun j _ => (criticalMass_pos hn j).le)
  have hs := area_le_sq_total (x := x) (n := n)
    (fun j _ => (criticalMass_pos hn j).le)
  have hHt : H ≤ total x n := by nlinarith
  refine ⟨rate n / (2*H), (le_div_iff₀ (by positivity)).mpr (by linarith [hR.1]), ?_⟩
  have hbal : total x n - area x n = rate n * H := prefix_balance hR n
  change total x n - area x n = area x n + _ * area x n + _
  rw [hbal, ← hH2, critical]
  field_simp
  ring

theorem area_growth {n : ℕ} {x y : ℕ → ℝ}
    (hx : ∀ j < n, 0 ≤ x j) (hy : ∀ j < n, 0 ≤ y j)
    (hxy : ∀ j < n, x j ≤ y j) :
    area y n - area x n ≤ (total x n + total y n) * (total y n - total x n) :=
  area_increment hxy (fun _ hj =>
    add_le_add (mass_le_total hx hj) (mass_le_total hy hj))

theorem profile_unique {n : ℕ} (hn : 0 < n) {y : ℕ → ℝ}
    (hy : ∀ j < n, 0 < y j)
    (hord : ∀ i < n, ∀ j < i, y j ≤ y i)
    (htot : total y n < 1 / 4)
    (htest : PrefixTest (rate n) y n)
    (hpay : ∀ R : ℝ, 1 ≤ R → charged (critical n) y n R) :
    ∀ i < n, y i = criticalMass n i := by
  let x := criticalMass n
  have hxy : ∀ i < n, x i ≤ y i := ordered_dominates (rate_spec hn).1 hy hord htot htest
  have hx : total x n < 1/4 := critical_total_lt hn
  have hinc := area_growth (x := x) (y := y) (n := n)
    (fun j _ => (criticalMass_pos hn j).le) (fun j hj => (hy j hj).le) hxy
  intro i hi
  by_contra hne
  have hstrict : total x n < total y n :=
    Finset.sum_lt_sum (fun j hj => hxy j (Finset.mem_range.mp hj))
      ⟨i, Finset.mem_range.mpr hi, lt_of_le_of_ne (hxy i hi) (Ne.symm hne)⟩
  have hgap : area y n - area x n < 1/2 * (total y n - total x n) :=
    lt_of_le_of_lt hinc (mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hstrict))
  have hm : mismatch x n ≤ mismatch y n := by
    unfold mismatch
    nlinarith only [hinc, mul_nonneg (sub_nonneg.mpr hstrict.le)
      (show 0 ≤ 1 - total x n - total y n by linarith)]
  obtain ⟨R,hR,he⟩ := cutoff_exists hn
  have hprice := mul_le_mul_of_nonneg_left
    (sub_le_sub_left hm (critical n)) (sub_nonneg.mpr hR)
  have hcrit : critical n - mismatch x n = area x n := calibrated_mismatch hn
  rw [hcrit] at hprice
  change total x n - area x n = area x n + (R-1)*area x n + critical n / R at he
  have hp := hpay R hR
  unfold charged at hp
  linarith only [he, hp, hprice, hgap]

end CommonExtrema
