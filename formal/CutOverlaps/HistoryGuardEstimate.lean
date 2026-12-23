import CutOverlaps.HistoryGuardTranslation

/-! All polynomial factors cost an arbitrarily small exponential.
The growth bound for the raw translations is needed at both ends
of the first-difference test. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

theorem poly (k : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (x+1)^k ≤ Real.exp (ε*x) := by
  have pay := (isLittleO_pow_exp_pos_mul_atTop (k+1) pos).bound zero_lt_one
  filter_upwards [pay,eventually_ge_atTop 1,eventually_ge_atTop ((2:ℝ)^k)] with x fee h1 h2
  have hx : 0 ≤ x := zero_le_one.trans h1
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx _),one_mul,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at fee
  calc
    _ ≤ (2*x)^k := pow_le_pow_left₀ (by positivity) (by linarith) k
    _ ≤ x^(k+1) := by
      rw [mul_pow,pow_succ']
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hx _)
    _ ≤ _ := fee

namespace Series
variable (r : Series q s)

theorem top : Tendsto (fun i => (r.n i : ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp r.go

variable [Fintype A] (v : AbsoluteValue ℂ ℝ)

theorem prefixes (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ w ∈ r.W i, ∀ j ≤ w.length,
      v (lin q (w.take j)) ≤ Real.exp ((max 0 (drift v r) + ε) * r.n i) := by
  filter_upwards [close v r ε pos] with i bound
  intro w hw j hj
  rw [r.len i w hw] at hj
  have h := (abs_le.mp (bound w hw j hj)).2
  have a := mul_le_mul (le_max_right 0 (drift v r)) (Nat.cast_le.mpr hj : (j:ℝ) ≤ r.n i)
    (Nat.cast_nonneg _) (le_max_left _ _)
  rw [←Real.log_le_log_iff (v.pos (nonzero _ _)) (Real.exp_pos _),Real.log_exp]
  linarith

theorem differences (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ w ∈ r.W i, ∀ u ∈ r.W i,
      v (shift q w - shift q u) ≤ Real.exp ((max 0 (drift v r) + ε) * r.n i) := by
  obtain ⟨B,pb,b⟩ := digit v q
  have half := half_pos pos
  filter_upwards [prefixes r v _ half,r.top.eventually (poly 2 half),
    r.top.eventually (eventually_ge_atTop (2*B))] with i pref bounds big
  intro w hw u hu
  let x := (r.n i : ℝ)
  let H := Real.exp ((max 0 (drift v r) + ε/2)*x)
  have high (z) (hz : z ∈ r.W i) : v (shift q z) ≤ x * H * B := by
    simpa only [r.len _ _ hz] using translation v b (pref z hz)
  have posx : 0 ≤ x := Nat.cast_nonneg _
  have sq : x*(2*B) ≤ (x+1)^2 := by
    have hx : 2*B ≤ x := big
    nlinarith [mul_le_mul_of_nonneg_left hx posx]
  rw [sub_eq_add_neg]
  refine (v.add_le _ _).trans ?_
  rw [v.map_neg]
  calc
    _ ≤ x*H*B + x*H*B := add_le_add (high w hw) (high u hu)
    _ = x*(2*B)*H := by ring
    _ ≤ Real.exp (ε/2*x) * H :=
      mul_le_mul_of_nonneg_right (sq.trans bounds) (Real.exp_pos _).le
    _ = _ := by unfold H x; rw [←Real.exp_add]; congr 1; ring

end Series

end CutOverlaps.History.Sets.Guard
