import RankTwoDynamics.Residual

/-! The optimal rank-two coefficient improves when at least two
atoms share the largest internal mass. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

def tieCoeff (m : ℝ) := (m-1)/m

theorem tieCoeff_pos {m : ℝ} (hm : 1 < m) : 0 < tieCoeff m :=
  div_pos (sub_pos.mpr hm) (by linarith only [hm])

theorem tie_root {m a r p : ℝ} (hm : 1 < m) (ha : a ≤ r)
    (hd : 0 ≤ r^2-m*a^2-p) : Real.sqrt (tieCoeff m*p) ≤ r-a := by
  have hm' : 0 < m := by linarith only [hm]
  apply Real.sqrt_le_iff.mpr
  refine ⟨sub_nonneg.mpr ha, ?_⟩
  rw [tieCoeff, div_mul_eq_mul_div, div_le_iff₀ hm']
  linarith only [mul_nonneg (sub_nonneg.mpr hm.le) hd, sq_nonneg (r-m*a)]

theorem tie_quadratic {m a r p : ℝ} (hm : 1 < m) (hr : 0 ≤ r)
    (hy : 0 ≤ r-m*a) (hp : r*(r-a) ≤ p) :
    tieCoeff m * r^2 ≤ p ∧ r^2 + r * (r - m*a)/(m-1) ≤ p/tieCoeff m := by
  have hm' : 0 < m := by linarith only [hm]
  constructor
  · rw [tieCoeff, div_mul_eq_mul_div, div_le_iff₀ hm']
    linarith only [mul_le_mul_of_nonneg_right hp hm'.le, mul_nonneg hr hy]
  have hm1 : 0 < m-1 := sub_pos.mpr hm
  rw [tieCoeff, div_div_eq_mul_div, le_div_iff₀ hm1, add_mul, div_mul_cancel₀ _ hm1.ne']
  linarith only [mul_le_mul_of_nonneg_right hp hm'.le]

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)
  {S : Finset X} {a η : ℝ}

include op in
theorem leader_cross (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) :
    internal D μ * (internal D μ - a) ≤ prob μ := by
  have hu := (leader_diagonal μ D op hd h hl).2
  have hb := (min_le_left ((1-η)*a) (internal D μ-(S.card : ℝ)*a)).trans
    (mul_le_of_le_one_left hl.pos.le (sub_le_self _ hl.gap.le))
  have hq := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (leader_capacity μ D op hd hl))
  linarith only [hu, hq]

include op in
theorem leader_sharp (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (hm : 1 < (S.card : ℝ)) :
    let m := (S.card : ℝ)
    let r := internal D μ
    tieCoeff m * r^2 ≤ prob μ ∧
    r^2 + r * (r - m*a)/(m-1) ≤ prob μ/tieCoeff m :=
  tie_quadratic hm (internal_nonneg D μ) (sub_nonneg.mpr (leader_capacity μ D op hd hl))
    (leader_cross μ D op hd h hl)

theorem leader_step_bound (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (hm : 1 < (S.card : ℝ)) :
    prob (op.uncross μ) ≤ prob μ * (1 - Real.sqrt (tieCoeff S.card * prob μ))^2 := by
  obtain ⟨s, hs⟩ := hl.populated
  have ha : a ≤ internal D μ := (hl.mass s hs).symm.le.trans (point_le μ D (hl.internal hs))
  have hroot := tie_root hm ha (leader_diagonal μ D op hd h hl).1
  have hu (x : X) (hx : x ∈ interiorSet D) :
      keep μ x ≤ 1 - Real.sqrt (tieCoeff S.card * prob μ) := by
    rw [keep, degree_eq D op μ hd h hx]
    linarith only [hroot, leader_max μ D hl hx]
  refine (step_lift μ D op hd h ?_).1
  intro x y hc
  obtain ⟨hx, hy, _⟩ := data D h hc
  rw [sq]
  exact mul_le_mul (hu x hx) (hu y hy) (keep_nonneg μ y) ((keep_nonneg μ x).trans (hu x hx))

end LinearRate.RankTwo
