import PeakFlat.Bridge.ShiftSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Geometric bounds from a finite-dimensional shift orbit.
For a null sequence the coefficients reconstructing its K-th translate
converge to zero. One long translate therefore contracts. -/

noncomputable section
namespace PeakBridge
open Filter Topology Finset

theorem recurrence_bound {f : ℕ → ℝ} {d k : ℕ} {c : Fin d → ℝ}
    (hk : d ≤ k) (h : ∀ n, f (n+k) = combine f c n)
    {q : ℝ} (hq : 0 < q) (hw : (∑ i, |c i| * q^i.val) ≤ q^k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n| ≤ C*q^n := by
  let C := ∑ i ∈ range k, |f i|/q^i
  have hC : 0 ≤ C := sum_nonneg (fun _ _ => by positivity)
  refine ⟨C,hC,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < k
    · rw [← div_le_iff₀ (by positivity : (0:ℝ)<q^n)]
      exact single_le_sum (f:=fun i => |f i|/q^i) (fun _ _ => by positivity) (mem_range.mpr hn)
    let a := n-k
    have he : a+k=n := Nat.sub_add_cancel (le_of_not_gt hn)
    calc
      |f n| = |combine f c a| := by rw [← h,he]
      _ ≤ ∑ i, |f (a+i.val)*c i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, C*q^a*(|c i| * q^i.val) := by
        refine sum_le_sum (fun i _ => ?_)
        rw [abs_mul]
        have hij := ih (a+i.val) (by omega)
        exact (mul_le_mul_of_nonneg_right hij (abs_nonneg _)).trans_eq (by rw [pow_add]; ring)
      _ ≤ C*q^a*q^k := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hw (by positivity)
      _ = C*q^n := by rw [mul_assoc,← pow_add,he]

theorem FiniteShifts.growth {f : ℕ → ℝ} (hf : FiniteShifts f) :
    ∃ q C : ℝ, 1 ≤ q ∧ 0 ≤ C ∧ ∀ n, |f n| ≤ C*q^n := by
  obtain ⟨⟨d,c⟩,h⟩ := hf.recurrence
  let q := 1+∑ i, |c i|
  have hq : 1 ≤ q := le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _))
  have hw : (∑ i, |c i| * q^i.val) ≤ q^d := by
    rcases d with _|d
    · simp
    calc
      _ ≤ ∑ i, |c i| * q^d :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hq (Nat.le_of_lt_succ i.isLt)) (abs_nonneg _))
      _ ≤ q^(d+1) := by
        rw [← sum_mul,pow_succ']
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (pow_nonneg (zero_le_one.trans hq) _)
  have h' (n : ℕ) : f (n+d)=combine f c n := by
    exact (h n).trans (sum_congr rfl (fun _ _ => mul_comm _ _))
  obtain ⟨C,hC,H⟩ := recurrence_bound le_rfl h' (zero_lt_one.trans_le hq) hw
  exact ⟨q,C,hq,hC,H⟩

theorem fit_tends_to_zero {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) (d : ℕ) :
    Tendsto (fun k => ∑ i, |fit f d k i|) atTop (𝓝 0) := by
  have hi (i : Fin d) : Tendsto (fun k => fit f d k i) atTop (𝓝 0) := by
    let A := (hankel f d)⁻¹
    have hj (j : Fin d) : Tendsto (fun k => A i j * f (j.val+k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero,Nat.add_comm _ j.val] using
        (h.comp (tendsto_add_atTop_nat j.val)).const_mul (A i j)
    have hs := tendsto_finset_sum univ (fun j _ => hj j)
    simpa only [sum_const_zero] using hs
  have hs := tendsto_finset_sum univ (fun i _ => (hi i).abs)
  simpa only [abs_zero,sum_const_zero] using hs

theorem FiniteShifts.geometric {f : ℕ → ℝ} (hf : FiniteShifts f)
    (h : Tendsto f atTop (𝓝 0)) :
    ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ C ∧ ∀ n, |f n| ≤ C*q^n := by
  obtain ⟨d,hrec⟩ := hf.reconstruct
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop d).and
    ((fit_tends_to_zero h d).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  have hk0 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hkp : (0:ℝ) < k := zero_lt_one.trans_le hk0
  have hex : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ 1/2 ≤ q^k := by
    let a : ℝ := 1/(2*k)
    have hp : 0 < a := by unfold a; positivity
    have ha : a ≤ 1/2 := by unfold a; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    refine ⟨1 + -a,by linarith, by linarith,?_⟩
    exact le_trans (le_of_eq (by unfold a; field_simp; ring))
      (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -a) k)
  obtain ⟨q,hp,hq,hkq⟩ := hex
  have hw : (∑ i, |fit f d k i| * q^i.val) ≤ q^k := by
    refine le_trans ?_ ((le_of_lt hk').trans hkq)
    exact sum_le_sum (fun i _ => mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ hp.le hq.le))
  obtain ⟨C,hC,H⟩ := recurrence_bound hk.le (hrec k) hp hw
  exact ⟨q,C,hp,hq,hC,H⟩

theorem null_of_square_summable {f : ℕ → ℝ} (hs : Summable (fun n => |f n|^2)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs,abs_abs,Real.sqrt_zero] using
    hs.tendsto_atTop_zero.sqrt

end PeakBridge
