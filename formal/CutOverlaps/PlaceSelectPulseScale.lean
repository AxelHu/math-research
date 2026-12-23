import CutOverlaps.PlaceSelectPulseProduct

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers
variable {B : Type*} [NeZero n] {V : Submodule ℝ ℂ} {q : Frame A}
namespace Pulse
variable (W : B → Word A n)

open scoped ENNReal NNReal

variable {t s x : ℝ}

theorem growth (B : ℕ) (pos : 0 < x) :
    ∃ Z : ℝ, ∀ n : ℕ, B * (n:ℝ)+1 ≤ Z * (2:ℝ)^(x*n) := by
  let a := (2:ℝ)^x
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) pos
  let Z := max 1 ((B:ℝ)/(a-1))
  have hz : 1 ≤ Z := le_max_left _ _
  have hB : (B:ℝ) ≤ Z*(a-1) := (div_le_iff₀ (by linarith)).mp (le_max_right _ _)
  refine ⟨Z,fun n => ?_⟩
  rw [Real.rpow_mul_natCast (by norm_num)]
  change _ ≤ Z*a^n
  have b := one_add_mul_sub_le_pow (show -1 ≤ a by linarith) n
  exact le_trans (by linarith [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg n)])
    (mul_le_mul_of_nonneg_left b (zero_le_one.trans hz))

theorem adjust (B C : ℕ) (less : t < s) :
    ∃ M : ℝ, ∀ n : ℕ, (B * (n:ℝ)+1) * (2:ℝ)^(t*(n+C:ℝ)) * (8*period n)^s ≤ M := by
  obtain ⟨Z,all⟩ := growth B (sub_pos.mpr less)
  refine ⟨Z*(2:ℝ)^(t*C)*8^s,fun n => ?_⟩
  have hp := period_pos n
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (all n)
    (by positivity)) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hp.le,Ball.period_power,tolerance]
  calc
    _ = Z*((2:ℝ)^((s-t)*n) * 2^(t*(n+C:ℝ)) * 2^(-(n*s:ℝ))) * 8^s := by ring
    _ = _ := by
      rw [←Real.rpow_add (by norm_num : (0:ℝ) < 2),←Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 3
      ring

theorem bracket (pos : 0 < x) (small : x < 1) :
    ∃ n : ℕ, 1 ≤ n ∧ 4*period n ≤ x ∧ x ≤ 8*period n := by
  have h : ∃ n : ℕ, 4 * period n ≤ x :=
    ((Ball.periods_zero.const_mul (4:ℝ)).eventually
      (ge_mem_nhds (show 4*0 < x by linarith))).exists
  refine ⟨Nat.find h,?_,Nat.find_spec h,?_⟩
  · by_contra! le
    have a := Nat.find_spec h
    rw [show Nat.find h = 0 by omega,
      show period 0 = 1 by simp [period,tolerance]] at a
    linarith
  cases e : Nat.find h with
  | zero => rw [show period 0 = 1 by simp [period,tolerance]]; linarith
  | succ n =>
    have pre := lt_of_not_ge (Nat.find_min h (show n < Nat.find h by omega))
    rw [←Ball.period_double] at pre
    linarith

theorem abundant (compact : IsCompact K)
    (small : ENNReal.ofReal t < upperBox K) (B C : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ E : Finset ℂ, (E : Set ℂ) ⊆ K ∧
      (E : Set ℂ).Pairwise (fun u v => 4*period n < dist u v) ∧
      (B * (n:ℝ)+1) * (2:ℝ)^(t*(n+C:ℝ)) ≤ E.card := by
  obtain ⟨s,hs,lo,hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp small
  have less : t < s := lt_of_not_ge fun e => lo.not_ge (ENNReal.ofReal_le_ofReal e)
  obtain ⟨M,all⟩ := adjust B C less
  by_contra! no
  apply hi.not_ge
  apply upper_le K hs
  refine ⟨M,fun r hr hr1 => ?_⟩
  obtain ⟨n,hn,left,right⟩ := bracket hr hr1
  obtain ⟨E,sub,gap,lim⟩ := Split.net compact n
  let R : ℝ≥0 := ⟨4*period n,mul_nonneg (by norm_num) (period_pos _).le⟩
  refine ⟨E.card,(coveringNumber_anti (show R ≤ r from left)).trans (lim R rfl),?_⟩
  exact (mul_le_mul (no n hn E sub gap).le (Real.rpow_le_rpow hr.le right hs)
    (by positivity) (by positivity)).trans (all n)

end Pulse
end Variation

end CutOverlaps.History.Sets
