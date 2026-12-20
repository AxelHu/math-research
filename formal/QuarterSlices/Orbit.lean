import QuarterSlices.Frequencies
import QuarterSlices.Mean
import QuarterSlices.Digits

/-! Sum the gains on four copies of the signed chart. The observable
is defined on the uncut circle by the least first-level cap. At any
partition boundary the only bound we need is the original cap 13. -/

noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
namespace QuarterSlices.Orbit

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open SliceOscillations SliceOscillations.Rotation SliceOscillations.Branches
open SliceOscillations.Strips SliceOscillations.Certified

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Frequencies
open scoped Classical

theorem some_cap (v : Circle) : ∃ m : ℕ, 0 < m ∧ Children.Cap v m :=
  ⟨13,by decide,Rows.cap v⟩

def bound (v : Circle) := Nat.find (some_cap v)

theorem bound_pos (v : Circle) : 0 < bound v := (Nat.find_spec (some_cap v)).1

theorem bound_valid (v : Circle) : Children.Cap v (bound v) := (Nat.find_spec (some_cap v)).2

theorem bound_le {v : Circle} {m : ℕ} (p : 0 < m) (c : Children.Cap v m) :
    bound v ≤ m := Nat.find_min' (some_cap v) ⟨p,c⟩

def saving (x : Torus) : ℝ := Real.log 13 - Real.log (bound (e x))

theorem saving_pos (x : Torus) : 0 ≤ saving x := by
  have r : bound (e x) ≤ 13 := bound_le (by decide) (Rows.cap _)
  exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast bound_pos (e x)) (by exact_mod_cast r))

def edge (n : ℕ) (a : Point) := Real.arctan a.val + n * (Real.pi/2)

theorem edge_length (n : ℕ) (a b : Point) : edge n b ≤ edge n a + 2*Real.pi := by
  unfold edge
  linarith [Real.arctan_lt_pi_div_two b.val,Real.neg_pi_div_two_lt_arctan a.val,Real.pi_pos]

theorem edge_mono (n : ℕ) {a b : Point} (h : a.val < b.val) : edge n a ≤ edge n b :=
  add_le_add_left (Real.arctan_strictMono h).le _

theorem phase (x : ℝ) : e (x:Torus) = Circle.exp x := by
  unfold e
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,
    div_self (by positivity : 2*Real.pi ≠ 0),one_mul]

theorem coordinate (t : ℝ) (n : ℕ) :
    Chart.coordinate (e ((Real.arctan t + n * (Real.pi/2):ℝ):Torus)) t := by
  rw [phase]
  simp only [Chart.coordinate,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  induction n with
  | zero =>
    left
    simp only [Nat.cast_zero,zero_mul,add_zero,Real.sin_arctan,Real.cos_arctan]
    ring
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,Real.sin_add_pi_div_two,Real.cos_add_pi_div_two]
    rcases ih with q|q
    · right
      rw [q]
      ring
    left
    rw [q]
    ring

theorem arc_chart {a b : Point} {x : Torus} {n : ℕ}
    (hx : x ∈ arc (edge n a) (edge n b)) :
    ∃ t : ℝ, a.val < t ∧ t < b.val ∧ Chart.coordinate (e x) t := by
  obtain ⟨w,⟨p,q⟩,rfl⟩ := hx
  let y := w - n * (Real.pi/2)
  have l : Real.arctan a.val < y := by unfold edge at p; unfold y; linarith
  have h : y < Real.arctan b.val := by unfold edge at q; unfold y; linarith
  have m := Real.arctan_tan ((Real.neg_pi_div_two_lt_arctan _).trans l)
    (h.trans (Real.arctan_lt_pi_div_two _))
  refine ⟨Real.tan y,Real.arctan_strictMono.lt_iff_lt.mp (l.trans_eq m.symm),
    Real.arctan_strictMono.lt_iff_lt.mp (m.trans_lt h),?_⟩
  have s := coordinate (Real.tan y) n
  rw [m,show y+n*(Real.pi/2) = w by unfold y;ring] at s
  exact s

theorem band {T : Table} {a b : Point} (h : T.ok a b) (n : ℕ) :
    gain saving (edge n a) (edge n b) (angle a b * Real.log 13 - T.energy a b) := by
  induction T generalizing a b with
  | leaf m u v =>
    obtain ⟨ha,hb,_,pr,rows⟩ := check_leaf h
    obtain ⟨p,q,_⟩ := price_sound pr
    have lm : 0 ≤ Real.log 13 - Real.log m :=
      sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast p) (by exact_mod_cast q))
    rw [Table.energy,← mul_sub,show angle a b = edge n b - edge n a by unfold angle edge;ring]
    apply local_gain (edge_length _ _ _) lm
    intro x hx
    obtain ⟨t,l,r,c⟩ := arc_chart hx
    have t' := bound_le p (Digits.cap ha hb rows c l r)
    exact sub_le_sub_left (Real.log_le_log (by exact_mod_cast bound_pos (e x))
      (by exact_mod_cast t')) _
  | fork c l r ih jh =>
    obtain ⟨hl,hr⟩ := check_fork h
    have joined := Frequencies.join saving_pos (edge_mono n (Table.sound hl).1)
      (edge_mono n (Table.sound hr).1) (edge_length _ _ _) (ih hl) (jh hr)
    rw [Table.energy]
    convert joined using 1
    unfold angle
    ring

def start (n : ℕ) := edge n left

def perQuarter := (Real.pi/2) * Real.log 13 - chart.energy left right

theorem quarter (n : ℕ) : gain saving (start n) (start (n+1)) perQuarter := by
  have h := band accepted n
  rw [chart_period] at h
  have idx : edge n right = start (n+1) := by
    simp only [start,edge,left,right,Point.val,Int.cast_neg,Int.cast_one,
      div_one,Real.arctan_neg,Real.arctan_one,Nat.cast_succ]
    ring
  rw [idx] at h
  exact h

theorem total : rate saving (perQuarter+perQuarter+(perQuarter+perQuarter)) := by
  have step (n : ℕ) : start (n+1) = start n + Real.pi/2 := by
    unfold start edge
    rw [Nat.cast_succ]
    ring
  have r : start 1 = start 0 + Real.pi/2 := step 0
  have s : start 2 = start 1 + Real.pi/2 := step 1
  have t : start 3 = start 2 + Real.pi/2 := step 2
  have u : start 4 = start 3 + Real.pi/2 := step 3
  have p := Real.pi_pos
  have l := Frequencies.join saving_pos (a:=start 0) (c:=start 1) (b:=start 2)
    (by linarith) (by linarith) (by linarith) (quarter 0) (quarter 1)
  have h := Frequencies.join saving_pos (a:=start 2) (c:=start 3) (b:=start 4)
    (by linarith) (by linarith) (by linarith) (quarter 2) (quarter 3)
  have a := Frequencies.join saving_pos (a:=start 0) (c:=start 2) (b:=start 4)
    (by linarith) (by linarith) (by linarith) l h
  refine rate.move a (fun x => ?_) le_rfl
  by_cases mem : x ∈ arc (start 0) (start 4)
  · rw [indicator_of_mem mem]
  rw [indicator_of_notMem mem]
  exact saving_pos x

theorem average {σ : ℝ} (p : exponent < σ) :
    ∀ᶠ k : ℕ in atTop, ∀ v : Circle,
    (∑ i ∈ Finset.range k, Real.log (bound (v * spin i))) ≤ (k:ℝ) * (σ * Real.log 125) := by
  have q : 0 < Real.log 125 := Real.log_pos (by norm_num)
  have margin : (Real.log 13 - σ * Real.log 125) * (2 * Real.pi) <
      perQuarter+perQuarter+(perQuarter+perQuarter) := by
    have g := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right p Real.pi_pos) q
    unfold perQuarter
    linarith only [g,angular_mean]
  filter_upwards [total _ margin,eventually_gt_atTop 0] with k h hk v
  have f := h (e.symm v)
  simp only [SliceOscillations.Orbit.UniformOrbit.block,Averages.Maximal.avg,saving,
    Rotation.step,e.apply_symm_apply,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at f
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [lt_inv_mul_iff₀ kp] at f
  linarith only [f]

end QuarterSlices.Orbit
