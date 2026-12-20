import LinearRate.TwoTime

/-! The comparison orbit for the finite-time bound. The initial
crossing probability can exceed one half, so the first comparison
uses the global maximum of the quadratic. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

def halfOrbit : ℕ → ℝ
  | 0 => 1 / 2
  | n+1 => halfOrbit n * (1 - halfOrbit n)

def advance (x : ℝ) := x - x^2/2

theorem halfOrbit_bounds (n : ℕ) : 0 < halfOrbit n ∧ halfOrbit n ≤ 1/2 := by
  induction n with
  | zero => norm_num [halfOrbit]
  | succ n ih =>
    rw [halfOrbit]
    have hp : 0 < 1 - halfOrbit n := by linarith only [ih.2]
    exact ⟨mul_pos ih.1 hp, by linarith only [ih.2, sq_nonneg (halfOrbit n)]⟩

theorem halfOrbit_step (n : ℕ) : 2 * halfOrbit (n+1) = advance (2 * halfOrbit n) := by
  rw [halfOrbit, advance]
  ring

theorem advance_max (x : ℝ) : advance x ≤ 1/2 ∧ (advance x = 1/2 ↔ x = 1) := by
  have he : 1/2 - advance x = (1-x)^2/2 := by
    unfold advance
    ring
  refine ⟨by linarith only [he, sq_nonneg (1-x)], ?_⟩
  constructor
  · intro hx
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
      (show (1-x)^2 = 0 by linarith only [he,hx]))).symm
  intro hx
  norm_num [hx,advance]

theorem advance_strict {x y : ℝ} (h : x < y) (hy : y ≤ 1) : advance x < advance y := by
  have hp : 0 < (y-x) * (2-y-x) :=
    mul_pos (sub_pos.mpr h) (by linarith only [h,hy])
  unfold advance
  linarith only [hp]

variable {X : Type*} [Lattice X] [MeasurableSpace X] (μ : ProbabilityMeasure X)

/-- The uniform law on a crossing pair. -/
def fullPair : Prop :=
  ∃ x y : X, (x,y) ∈ crossings X ∧ point μ x = 1/2 ∧ point μ y = 1/2

def radius (μ : ProbabilityMeasure X) : ℝ := Real.sqrt (2 * prob μ)

theorem radius_nonneg : 0 ≤ radius μ := Real.sqrt_nonneg _

theorem radius_sq : radius μ ^ 2 = 2 * prob μ :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (prob_nonneg μ))

variable [OrderTop X] (D : Dimension X) (op : Operations X)

include op in
theorem full_pair_iff (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    fullPair μ ↔ radius μ = 1 ∧ extremal μ D := by
  constructor
  · rintro ⟨x,y,hc,hx,hy⟩
    have hn : 0 ≤ (μ : Measure X).real (interiorSet D \ ({x} ∪ {y})) :=
      ENNReal.toReal_nonneg
    rw [complement_mass μ D op hd h hc] at hn
    have hr : internal D μ = 1 := by linarith only [hx,hy,hn,internal_le D μ]
    have hx' : 2 * point μ x = internal D μ := by linarith only [hx,hr]
    have hy' : 2 * point μ y = internal D μ := by linarith only [hy,hr]
    refine ⟨?_,Or.inr ⟨x,y,hc,hx',hy'⟩⟩
    rw [radius, twins_prob μ D op hd h hc hx' hy', hx]
    norm_num
  rintro ⟨hr, hz | ⟨x,y,hc,hx,hy⟩⟩
  · rw [radius, hz, mul_zero, Real.sqrt_zero] at hr
    exact (zero_ne_one hr).elim
  have he := radius_sq μ
  rw [hr, twins_prob μ D op hd h hc hx hy] at he
  have hp : point μ x + 1/2 ≠ 0 := ne_of_gt (by linarith only [point_nonneg μ x])
  have hh : (point μ x-1/2) * (point μ x+1/2) = 0 := by linarith only [he]
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hp)
  exact ⟨x,y,hc,ht,by linarith only [ht,hx,hy]⟩

theorem radius_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    radius (op.uncross μ) ≤ advance (radius μ) ∧
    (radius (op.uncross μ) = advance (radius μ) ↔ extremal μ D) := by
  have he : advance (radius μ) = radius μ - prob μ := by
    rw [advance, radius_sq]
    ring
  rw [he, le_sub_iff_add_le, eq_sub_iff_add_eq]
  exact ⟨root_step μ D op hd h,root_step_eq μ D op hd h⟩

theorem radius_first (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    radius (op.uncross μ) ≤ 1/2 ∧ (radius (op.uncross μ) = 1/2 ↔ fullPair μ) := by
  obtain ⟨hl,he⟩ := radius_step μ D op hd h
  obtain ⟨hu,ha⟩ := advance_max (radius μ)
  rw [full_pair_iff μ D op hd h, ← ha, ← he]
  refine ⟨hl.trans hu, ?_⟩
  constructor
  · intro hh
    exact ⟨le_antisymm hu (hh.ge.trans hl),le_antisymm hl (hu.trans hh.ge)⟩
  exact fun h' => h'.2.trans h'.1

end LinearRate.RankTwo
