import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The lattice step of the Pisot upgrade: a bounded-denominator
completed trace becomes integral eventually, once its distance to the
integers tends to zero and its omitted conjugates decay exponentially.
No P.V. classification theorem is assumed in the proof of this step. -/
noncomputable section
namespace PeakFlat.PisotTraceLattice
open Filter Topology

private theorem integer_eq_of_real_dist_lt_one {a b : ℤ} (h : |(a:ℝ)-(b:ℝ)|<1) : a=b := by
  have h₁ : (-1:ℝ)<(a:ℝ)-(b:ℝ) := (abs_lt.mp h).1
  have h₂ : (a:ℝ)-(b:ℝ)<1 := (abs_lt.mp h).2
  have h₁' : (-1:ℤ)<a-b := by exact_mod_cast h₁
  have h₂' : a-b<1 := by exact_mod_cast h₂
  omega

theorem eventual_integer_completed_trace
    (f g : ℕ→ℝ) (D : ℕ) (hD : 0<D) (hL : ∀ n,∃ a : ℤ,g n=(a:ℝ)/(D:ℝ))
    {C q : ℝ} (hq : 0≤q) (hq₁ : q<1)
    (hErr : ∀ᶠ n in atTop,|f n-g n|≤C*q^n)
    (hNear : ∀ ε>0,∀ᶠ n in atTop,∃ k : ℤ,|f n-(k:ℝ)|<ε) :
    ∀ᶠ n in atTop,∃ k : ℤ,g n=(k:ℝ) ∧ |f n-(k:ℝ)|≤C*q^n := by
  have hD' : 0<(D:ℝ) := Nat.cast_pos.mpr hD
  let ε := 1/(3*(D:ℝ))
  have hε : 0<ε := by dsimp only [ε]; positivity
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).const_mul C
  rw [mul_zero] at hz
  filter_upwards [hErr,hNear ε hε,hz.eventually_lt_const hε] with n hn hKn hDecay
  obtain ⟨k,hK⟩ := hKn
  obtain ⟨m,hm⟩ := hL n
  have hDist : |g n-(k:ℝ)|<ε+ε := by
    have H := abs_add_le (g n-f n) (f n-(k:ℝ))
    rw [sub_add_sub_cancel,abs_sub_comm (g n) (f n)] at H
    exact H.trans_lt (add_lt_add (hn.trans_lt hDecay) hK)
  have hmDist : |(m:ℝ)-((D*k:ℤ):ℝ)|<1 := by
    rw [Int.cast_mul,Int.cast_natCast]
    have Hd := mul_lt_mul_of_pos_right hDist hD'
    rw [←abs_of_nonneg hD'.le,←abs_mul] at Hd
    rw [hm,show ((m:ℝ)/(D:ℝ)-(k:ℝ))*(D:ℝ)=(m:ℝ)-(D:ℝ)*(k:ℝ) by field_simp] at Hd
    have hFinish : (ε+ε)*(D:ℝ)<1 := by dsimp only [ε]; field_simp; norm_num
    rw [abs_of_nonneg hD'.le] at Hd
    exact Hd.trans hFinish
  have hInt := integer_eq_of_real_dist_lt_one hmDist
  have hEq : g n=(k:ℝ) := by
    rw [hm,hInt,Int.cast_mul,Int.cast_natCast,mul_comm,mul_div_cancel_right₀ _ hD'.ne']
  exact ⟨k,hEq,hEq ▸ hn⟩

#print axioms eventual_integer_completed_trace
end PeakFlat.PisotTraceLattice
