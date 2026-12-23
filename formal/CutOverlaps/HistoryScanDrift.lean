import CutOverlaps.HistoryScanColumn

/-! Moving the coefficients and columns along the first
translation adds an error proportional to the displacement,
not to the displacement divided by the observation scale. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components


namespace Walk
open scoped BigOperators

variable {M : ℕ} {s r C ε : ℝ} {g : ℂ → ℝ}

variable {I K : Set ℂ} {w b : ℂ → ℂ} {c : ℂ → ℝ} {x y a : ℂ} {k : ℕ}

def expense (M : ℕ) := 2*(M:ℝ)*(M+6*(M:ℝ)^2+2)

theorem expense_nn (M : ℕ) : 0 ≤ expense M := by unfold expense; positivity

variable (u : Column I M r ε w c b) (t : Test r g)
include u t

theorem Column.term (hx : x ∈ I) (hy : y ∈ I) (hk : k < 2*M) (a : ℂ) :
    |weight M k (c y) * g (Walk.line M w b k y 0)
      - weight M k (c x) * g (Walk.line M w b k x a)| * r ≤
      (M+6*(M:ℝ)^2)*r*dist y x + 2*dist y (x+a) := by
  let B := weight M k (c x)
  let C := weight M k (c y)
  let X := g (Walk.line M w b k x a)
  let Y := g (Walk.line M w b k y 0)
  have lhs : |(C-B)*Y| ≤ M*dist y x := by
    rw [abs_mul,abs_of_nonneg (t.bound _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (t.bound _).2).trans
      ((weight_speed _ _ _ _).trans (u.rate y hy x hx))
  have rhs : |B*(Y-X)| * r ≤ 2*(dist y (x+a) + 3*(M:ℝ)^2*r*dist y x) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _)
      (weight_bound _ _ _)) t.pos.le).trans
      ((t.speed _ _).trans (mul_le_mul_of_nonneg_left (u.line hx hy hk a) (by norm_num)))
  change |C*Y-B*X| * r ≤ _
  rw [show C*Y-B*X = (C-B)*Y+B*(Y-X) by ring]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) t.pos.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right lhs t.pos.le,rhs]

theorem Column.drift (hx : x ∈ I) (hy : y ∈ I) (a : ℂ) :
    |value M w c b g y 0 - value M w c b g x a| * r ≤
      2*(M:ℝ)*((M+6*(M:ℝ)^2)*r*dist y x + 2*dist y (x+a)) := by
  rw [value,value,←Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) t.pos.le).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun k hk => u.term t hx hy (Finset.mem_range.mp hk) a).trans ?_
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact le_rfl

theorem Column.price (hx : x ∈ I) (hy : y ∈ I) :
    |value M w c b g y 0 - value M w c b g x 0| * r ≤ expense M * dist y x := by
  have h := u.drift t hx hy 0
  rw [add_zero] at h
  refine h.trans ?_
  unfold expense
  have v := mul_le_of_le_one_right (by positivity : 0 ≤ (M:ℝ)+6*(M:ℝ)^2) u.small
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v (dist_nonneg (x:=y) (y:=x)))
    (Nat.cast_nonneg (α:=ℝ) M)]

theorem Column.error (bound : ε ≤ 1) (hx : x ∈ I) (hy : x+w x ∈ I) :
    |value M w c b g (x+w x) 0 - value M w c b g x 0 -
      (g ((x+b x)+(c x:ℂ)*w x) - g (x+b x))| ≤ expense M*r + 8*ε := by
  have h := u.drift t hx hy (w x)
  rw [dist_self,mul_zero,add_zero,dist_eq_norm,add_sub_cancel_left] at h
  have v := journey_close t u.pos (u.bound x hx) (x+b x) (w x) (u.step x hx)
  rw [←value_jump] at v
  have pay : |value M w c b g (x+w x) 0 - value M w c b g x (w x)| ≤ expense M*r := by
    apply le_of_mul_le_mul_right _ t.pos
    refine h.trans ?_
    unfold expense
    have step := u.step x hx
    have cap := step.trans (mul_le_of_le_one_left t.pos.le bound)
    have gr := mul_le_mul_of_nonneg_left cap (show 0 ≤ 2*(M:ℝ)*((M+6*(M:ℝ)^2)*r) by
      have := t.pos; positivity)
    have := t.pos
    linarith only [gr,show (0:ℝ) ≤ M*r*r by positivity]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp pay).1,(abs_le.mp v).1],
    by linarith only [(abs_le.mp pay).2,(abs_le.mp v).2]⟩

end Walk

end CutOverlaps.History.Sets.Scan
