import CutOverlaps.ClockPacketStart

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

variable {K : Set unitInterval} {q : Source K}
    {A n l v b : ℕ} {D ρ θ δ : ℝ}

theorem fee_upper (pos : 0 ≤ θ) (budget : three+8 ≤ θ*n)
    (pl : 0 < l) (pn : 0 < n) (le : v ≤ b*l*n) :
    allowanceAt l v n θ ≤ (b+6)*θ*l*n := by
  have hv : (v:ℝ) ≤ b*(l:ℝ)*n := by exact_mod_cast le
  have h : θ*n ≤ θ*l*n :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right pos (by exact_mod_cast pl))
      (Nat.cast_nonneg _)
  have h' : θ ≤ θ*n := le_mul_of_one_le_right pos (by exact_mod_cast pn)
  unfold allowanceAt fee
  linarith only [h,h',budget,mul_le_mul_of_nonneg_left hv pos]

theorem Costs.window (p : Costs q D (2*ρ*n) (A*n)) (reg : Regime D ρ θ A l n)
    (compact : IsCompact K) (live : K.Nonempty) (gap : (dimH K).toReal ≤ 1-2*δ)
    (pos : 0 ≤ δ) (low : (A+7)*θ ≤ δ*ρ) (budget : three+8 ≤ θ*n) (u : ℕ) :
    pointPrice q (u+l*width q) - pointPrice q u ≤ (1-δ)*(l*width q:ℕ) := by
  have w := p.wide reg
  have e := (p.typical reg).increment u
  have upper : l*width q ≤ A*l*n := by
    rw [Nat.mul_comm A l,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ w.2
  have f := fee_upper reg.pos.le budget reg.rows reg.size upper
  have b := (q.below compact live).trans (mul_le_mul_of_nonneg_left p.exponent ENNReal.toReal_nonneg)
  have d : q.data.information ≤ (1-2*δ)*width q + θ*n := by
    have el := mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg (α := ℝ) (width q))
    have dn : (dimH K).toReal ≤ 1 := by linarith only [gap,pos]
    have en := mul_le_mul_of_nonneg_right dn (show 0 ≤ D+1 by linarith only [p.nonneg])
    linarith only [b,el,en,reg.slack]
  have a := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) l)
  have h := (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α := ℝ) n)).trans
    ((mul_assoc δ ρ (n:ℝ)).le.trans (mul_le_mul_of_nonneg_left w.1 pos))
  have c := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) l)
  rw [Nat.cast_mul]
  unfold allowanceAt at f
  linarith only [e,f,a,c]

theorem regime_eventually (D : ℝ) (A : ℕ) (pos : 0 < θ) (low : 6*θ ≤ ρ) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Regime D ρ θ A l n ∧ three + 8 ≤ θ*n := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((A:ℝ)^2/θ^3)
  obtain ⟨r,hr⟩ := exists_nat_gt (max (D+1) (three+8)/θ)
  filter_upwards [eventually_ge_atTop (m+1)] with l hl
  filter_upwards [eventually_ge_atTop (r+1)] with n hn
  have a := (div_lt_iff₀ pos).mp (hr.trans_le
    (Nat.cast_le (α := ℝ) |>.mpr (show r ≤ n by omega)))
  rw [mul_comm] at a
  refine ⟨⟨pos,low,by omega,by omega,(le_max_left _ _).trans a.le,?_⟩,(le_max_right _ _).trans a.le⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ (by positivity : 0 < θ^3)).mp (hm.trans_le
    (Nat.cast_le (α := ℝ) |>.mpr (show m ≤ l by omega)))).le

end DistinctPressure.PacketGain.Clock
