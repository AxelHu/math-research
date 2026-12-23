import CutOverlaps.HistoryVarSchedule

/-! Prefix drift and rounding for a heterogeneous word schedule.
Every bound is uniform before selecting the current word. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Guard Sim

variable {A : Type*} {q : Frame A} {u w : List A} {i j n : ℕ}

namespace Schedule
variable [Fintype A] (r : Schedule A) (q : Frame A) (v : AbsoluteValue ℂ ℝ)

def pad (t : ℝ) (i : ℕ) : List A :=
  (spell (fun a => ⌊r.weight t a * r.n i⌋₊) Finset.univ).choose

theorem pad_count (t : ℝ) (i : ℕ) (a : A) :
    (r.pad t i).count a = ⌊r.weight t a * r.n i⌋₊ := by
  simpa only [if_pos (Finset.mem_univ a)] using
    (spell (fun b => ⌊r.weight t b * r.n i⌋₊) Finset.univ).choose_spec a

theorem pad_close {t : ℝ} (ht : 0 < t) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      |Real.log (v (lin q (r.pad t i))) - r.bias q v t * r.n i| ≤ ε * r.n i := by
  have top := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp r.go).const_mul_atTop pos
  filter_upwards [top.eventually (eventually_ge_atTop (∑ a, |Real.log (v (q.a a))|))] with i bound
  rw [log_lin,bias,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ bound)
  apply Finset.sum_le_sum
  intro a _
  rw [mul_right_comm (r.weight t a),←sub_mul,abs_mul,pad_count]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  have nonneg := mul_nonneg (r.weight_nonneg ht.le a) (Nat.cast_nonneg (α := ℝ) (r.n i))
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le nonneg))]
  linarith [Nat.lt_floor_add_one (r.weight t a * r.n i)]



theorem close (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ w ∈ r.W i, ∀ j ≤ r.n i,
      |Real.log (v (lin q (w.take j))) - r.drift q v * j| ≤ ε * r.n i := by
  let B := ∑ a, |Real.log (v (q.a a))|
  have b : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let δ := ε / (B+1)
  have d : 0 < δ := div_pos pos (by positivity)
  have small : δ * B ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) d.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  filter_upwards [r.uniform δ d] with i bound
  intro w hw j hj
  rw [log_lin,drift,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, δ * r.n i * |Real.log (v (q.a a))| := by
      apply Finset.sum_le_sum
      intro a _
      rw [mul_right_comm (r.p a),←sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (bound w hw j hj a) (abs_nonneg _)
    _ = δ * B * r.n i := by rw [←Finset.mul_sum,mul_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)

theorem total (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ w ∈ r.W i,
      |Real.log (v (lin q w)) - r.drift q v * r.n i| ≤ ε * r.n i := by
  filter_upwards [r.close q v ε pos] with i h
  intro w hw
  simpa only [←r.len i w hw,List.take_length] using h w hw _ le_rfl


omit [Fintype A] in
theorem top : Tendsto (fun i => (r.n i : ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp r.go



theorem prefixes (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ w ∈ r.W i, ∀ j ≤ w.length,
      v (lin q (w.take j)) ≤ Real.exp ((max 0 (r.drift q v) + ε) * r.n i) := by
  filter_upwards [r.close q v ε pos] with i bound
  intro w hw j hj
  rw [r.len i w hw] at hj
  have h := (abs_le.mp (bound w hw j hj)).2
  have a := mul_le_mul (le_max_right 0 (r.drift q v)) (Nat.cast_le.mpr hj : (j:ℝ) ≤ r.n i)
    (Nat.cast_nonneg _) (le_max_left _ _)
  rw [←Real.log_le_log_iff (v.pos (nonzero _ _)) (Real.exp_pos _),Real.log_exp]
  linarith

theorem differences (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ w ∈ r.W i, ∀ u ∈ r.W i,
      v (shift q w - shift q u) ≤ Real.exp ((max 0 (r.drift q v) + ε) * r.n i) := by
  obtain ⟨B,pb,b⟩ := digit v q
  have half := half_pos pos
  filter_upwards [r.prefixes q v _ half,r.top.eventually (poly 2 half),
    r.top.eventually (eventually_ge_atTop (2*B))] with i pref bounds big
  intro w hw u hu
  let x := (r.n i : ℝ)
  let H := Real.exp ((max 0 (r.drift q v) + ε/2)*x)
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



end Schedule

end CutOverlaps.History.Sets.Variation
