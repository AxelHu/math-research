import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Submultiplicativity from bounded oscillation on inverse branches.
The second factor may be any continuous nonnegative periodic function. -/

noncomputable section
namespace PeakCoeff
open Finset MeasureTheory

theorem unit_distortion (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ x, 0 ≤ g x) (hp : Function.Periodic g 1)
    {L : ℕ} (hL : 0 < L) {C : ℝ}
    (hd : ∀ x y : ℝ, |x-y| ≤ 1/L → f x ≤ C*f y) :
    (∫ x in (0:ℝ)..1, f x * g (L*x)) ≤
      C * (∫ x in (0:ℝ)..1, f x) * (∫ x in (0:ℝ)..1, g x) := by
  have hl : (0:ℝ)<L := by exact_mod_cast hL
  let a (i : ℕ) : ℝ := (i:ℝ) / L
  have hlen (i : ℕ) : a (i+1)-a i = (L:ℝ)⁻¹ := by
    simp only [a,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  have ha (i : ℕ) : a i ≤ a (i+1) := by
    rw [← sub_nonneg,hlen]
    positivity
  let G (x : ℝ) := g (L*x)
  have hG : Continuous G := hg.comp (continuous_const.mul continuous_id)
  let Z := ∫ x in (0:ℝ)..1, g x
  have per (i : ℕ) : (∫ x in a i..a (i+1), G x) = (L:ℝ)⁻¹ * Z := by
    unfold G Z
    rw [intervalIntegral.integral_comp_mul_left g hl.ne',smul_eq_mul]
    simp only [a,mul_div_cancel₀ _ hl.ne',Nat.cast_add,Nat.cast_one]
    have h := intervalIntegral.integral_comp_add_right (a:=0) (b:=1) g (i:ℝ)
    have hx (x : ℝ) : g (x + i) = g x := by simpa only [mul_one] using hp.nat_mul i x
    simp only [hx, zero_add, add_comm (1:ℝ) (i:ℝ)] at h
    rw [h]
  have cell (i : ℕ) :
      (∫ x in a i..a (i+1), f x * G x) ≤ C * (∫ x in a i..a (i+1), f x) * Z := by
    let J := ∫ x in a i..a (i+1), f x * G x
    have hJ (y : ℝ) (hy : y ∈ Set.Icc (a i) (a (i+1))) : J ≤ C*f y * ((L:ℝ)⁻¹*Z) := by
      rw [← per i, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (ha i) ((hf.mul hG).intervalIntegrable _ _)
        ((continuous_const.mul hG).intervalIntegrable _ _) (fun x hx => ?_)
      apply mul_le_mul_of_nonneg_right _ (hn _)
      apply hd
      rw [one_div,← hlen i,abs_sub_le_iff]
      exact ⟨sub_le_sub hx.2 hy.1,sub_le_sub hy.2 hx.1⟩
    have hi := intervalIntegral.integral_mono_on (ha i)
      ((continuous_const (y:=J)).intervalIntegrable (μ:=volume) _ _)
      (((continuous_const (y:=C)).mul hf).mul continuous_const |>.intervalIntegrable _ _) hJ
    simp only [Pi.mul_apply] at hi
    rw [intervalIntegral.integral_const,smul_eq_mul,hlen,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul] at hi
    apply le_of_mul_le_mul_left _ (inv_pos.mpr hl)
    exact hi.trans_eq (by ring)
  have hsum (u : ℝ → ℝ) (hu : Continuous u) :
      (∑ i ∈ range L, ∫ x in a i..a (i+1), u x) = ∫ x in (0:ℝ)..1, u x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hu.intervalIntegrable _ _)]
    simp [a,hl.ne']
  have h := sum_le_sum (s:=range L) (fun i _ => cell i)
  rw [hsum (fun x => f x * G x) (hf.mul hG),← sum_mul,← mul_sum,hsum _ hf] at h
  exact h

end PeakCoeff
