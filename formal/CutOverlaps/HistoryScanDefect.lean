import CutOverlaps.HistoryScanExponent
import CutOverlaps.ClockPacketGap

/-! Every scale has a subsequent interval with a uniform
information deficit. The interval length depends on the
packet but is comparable to the reference length. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable {q : Pack A} [Fintype A] (p : Normal F K D I V i r)
    {a : ℕ} {δ ρ E θ : ℝ}

theorem Costs.window (s : Costs q φ I E (2*ρ*n) (a*n))
    (reg : Clock.Regime E ρ θ a l n) (hθ : θ ≤ 1)
    (distortion : Distortion.Data φ I) (gap : (dimH K).toReal ≤ D-2*δ)
    (pos : 0 ≤ δ) (low : (2*a+11)*θ ≤ δ*ρ)
    (reserve : (dimH K).toReal * (Shield.toll distortion+1) ≤ θ*n)
    (budget : (0:ℝ)+5 ≤ θ*n) (u : ℕ) :
    pointPrice q p (u+l*width q φ) - pointPrice q p u ≤ (D-δ)*(l*width q φ:ℕ) := by
  have w := s.wide reg
  have e := (s.typical reg).increment p u 0
  have upper : l*width q φ ≤ a*l*n := by
    rw [Nat.mul_comm a l,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ w.2
  have f := fee_upper (J := 0) reg.pos.le hθ (by simpa using budget) reg.rows upper
  have d : q.limit p ≤ (D-2*δ)*width q φ + θ*n := by
    have el := mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg (α := ℝ) (width q φ))
    linarith only [baseline q p distortion,el,reserve]
  have add := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) l)
  have h := (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α := ℝ) n)).trans
    ((mul_assoc δ ρ (n:ℝ)).le.trans (mul_le_mul_of_nonneg_left w.1 pos))
  have c := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) l)
  rw [Nat.cast_mul]
  linarith only [e,f,add,c]

theorem defect (a : ℕ) (E : ℝ) (hρ : 0 < ρ)
    (gap : (dimH K).toReal ≤ D-2*δ) (pos : 0 < δ) :
    ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, ∀ q : Pack A, Costs q φ I E (2*ρ*n) (a*n) →
    ∃ v : ℕ, n ≤ v ∧ v ≤ b*n ∧
      ∀ u : ℕ, pointPrice q p (u+v) - pointPrice q p u ≤ (D-δ)*v := by
  obtain ⟨distortion⟩ := Shield.comparison p
  let θ := min 1 (min (ρ/6) (δ*ρ/(2*a+11)))
  have pt : 0 < θ := by unfold θ; positivity
  have small : 6*θ ≤ ρ := by
    have x : θ ≤ ρ/6 := min_le_of_right_le (min_le_left _ _)
    linarith only [x]
  have pay : (2*a+11)*θ ≤ δ*ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ)<2*a+11)).mp
      (min_le_of_right_le (min_le_right _ _))
  obtain ⟨l,⟨reg,long⟩⟩ := ((Clock.regime_eventually E a pt small).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/ρ)))).exists
  refine ⟨a*l,?_⟩
  filter_upwards [reg,reserve_room θ pt 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((dimH K).toReal * (Shield.toll distortion+1)/θ))]
    with n hn budget tall
  intro q s
  have w := s.wide hn.1
  refine ⟨l*width q φ,?_,?_,s.window p hn.1 (min_le_left _ _) distortion gap pos.le pay ?_
    (by simpa using budget)⟩
  · have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hρ).mp long)
      (Nat.cast_nonneg (α := ℝ) n)
    have t := mul_le_mul_of_nonneg_left w.1 (Nat.cast_nonneg (α := ℝ) l)
    rw [one_mul,mul_assoc] at h
    exact_mod_cast h.trans t
  · rw [Nat.mul_comm a l,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ w.2
  · rw [mul_comm θ]
    exact (div_le_iff₀ pt).mp tall

end CutOverlaps.History.Sets.Scan
