import CutOverlaps.HistoryGuardPool

/-! Take the padding proportion small enough for the available
pressure gain. The loss in both guards and the optional final tag
is then absorbed uniformly in the polynomial thinning. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

variable [Fintype A]

namespace Series
variable (r : Series q s)

theorem padding (hs : 0 < s) (z : List A) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      Real.exp (-(a * r.n i)) * ‖r.L i‖^s ≤ ‖(r.bundle t z i).R‖^s := by
  let ε := a / (5*s)
  have pe : 0 < ε := div_pos ha (by positivity)
  have id : 5*ε*s = a := by unfold ε; field_simp
  filter_upwards [(bias_small physical r).eventually (lt_mem_nhds (neg_neg_of_pos pe)),
    self_mem_nhdsWithin] with t bt ht
  filter_upwards [pad_close physical r ht ε pe,tag_cap physical r t z ε pe] with i pad tip
  let X := r.bundle t z i
  have p : 0 < ‖X.G‖ := norm_pos_iff.mpr X.positive
  have l : 0 < ‖X.L‖ := norm_pos_iff.mpr X.ne
  have k : 0 < ‖X.T‖ := norm_pos_iff.mpr X.regular
  have g : -(2*ε*r.n i) ≤ Real.log ‖X.G‖ := by
    have lo : -(ε*r.n i) ≤ Real.log ‖X.G‖ - bias physical r t*r.n i := (abs_le.mp pad).1
    linarith [mul_le_mul_of_nonneg_right bt.le (Nat.cast_nonneg (α := ℝ) (r.n i))]
  have tlo : -(ε*r.n i) ≤ Real.log ‖X.T‖ := (abs_le.mp tip).1
  have high : -(5*ε*r.n i) + Real.log ‖X.L‖ ≤ Real.log ‖X.R‖ := by
    rw [Bundle.R,norm_mul,norm_mul,norm_mul,Real.log_mul (by positivity) k.ne',
      Real.log_mul (by positivity) p.ne',Real.log_mul p.ne' l.ne']
    linarith
  change Real.exp (-(a * r.n i)) * ‖X.L‖^s ≤ ‖X.R‖^s
  rw [Real.rpow_def_of_pos l,Real.rpow_def_of_pos (norm_pos_iff.mpr X.slope_ne),
    ←Real.exp_add,Real.exp_le_exp,←id]
  linarith [mul_le_mul_of_nonneg_right high hs.le]

theorem price {x δ C H L R : ℝ} (positive : 0 ≤ L) (live : 0 ≤ H) (k : ℕ)
    (big : Real.exp (δ*x) ≤ C * L)
    (cost : Real.exp (-(δ/2*x)) * L ≤ R)
    (loss : (x+1)^k ≤ Real.exp (δ/4*x))
    (count : C ≤ (x+1)^k * H) :
    Real.exp (δ/4*x) ≤ H * R := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (δ/4*x))
  calc
    _ = Real.exp (-(δ/2*x)) * Real.exp (δ*x) := by
      rw [←Real.exp_add,←Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-(δ/2*x)) * ((Real.exp (δ/4*x) * H) * L) :=
      mul_le_mul_of_nonneg_left (big.trans (mul_le_mul_of_nonneg_right
        (count.trans (mul_le_mul_of_nonneg_right loss live)) positive)) (Real.exp_pos _).le
    _ = Real.exp (δ/4*x)*(H*(Real.exp (-(δ/2*x))*L)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cost live) (Real.exp_pos _).le

end Series

end CutOverlaps.History.Sets.Guard
