import PeakCoeff.WordContraction
import PeakCoeff.PhasePair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The constraint on words can be arbitrary, including a zero-frequency
constraint. A high power of the loss controls all exceptional words. -/
noncomputable section
namespace PeakCoeff
open Filter Topology Finset

theorem restricted_word_bound {ι : Type*} (w : ι → ℝ) (a : ι → ℂ)
    (hs : Summable w) (h : ∀ i, ‖a i‖ < w i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ (n : ℕ) (S : Set (Fin n → ι)),
      1 ≤ (∑' x : S, ∏ j, w (x.val j)) →
      ‖∑' x : S, ∏ j, a (x.val j)‖ ≤
        2*ρ^n*(∑' x : S, ∏ j, w (x.val j)) := by
  have hw (i : ι) := lt_of_le_of_lt (norm_nonneg _) (h i)
  let r i := ‖a i‖ / w i
  have hr (i : ι) : 0 ≤ r i ∧ r i < 1 :=
    ⟨div_nonneg (norm_nonneg _) (hw _).le,(div_lt_one (hw _)).mpr (h i)⟩
  obtain ⟨α,v,hα,hα1,hv,hvs,hv1,H⟩ := contraction_barrier w r
    (fun i => (hw i).le) hs hr
  let ρ := max α (∑' i, v i)
  have hρ : 0 < ρ := hα.trans_le (le_max_left _ _)
  refine ⟨ρ,hρ,max_lt hα1 hv1,?_⟩
  intro n S hS
  let X (x : S) := ∏ j, w (x.val j)
  let Y (x : S) := ∏ j, a (x.val j)
  let V (x : S) := ∏ j, v (x.val j)
  have hX : Summable X := (word_total w (fun i => (hw i).le) hs n).summable.subtype S
  have hV : Summable V := (word_total v hv hvs n).summable.subtype S
  have hXY (x : S) : ‖Y x‖ ≤ α^n * X x + V x := by
    have hh := H n x.val
    have he (i : ι) : w i*r i = ‖a i‖ := mul_div_cancel₀ _ (hw i).ne'
    simp only [he] at hh
    unfold Y
    rw [norm_prod]
    exact hh
  have hSm := (hX.mul_left (α^n)).add hV
  have hY := Summable.of_nonneg_of_le (fun x => norm_nonneg (Y x)) hXY hSm
  have hVρ : (∑' x, V x) ≤ ρ^n := by
    have H0 := word_total v hv hvs n
    have h0 : ∀ x : Fin n → ι, 0 ≤ ∏ j, v (x j) :=
      fun _ => prod_nonneg (fun _ _ => hv _)
    refine le_trans ?_ (pow_le_pow_left₀ (tsum_nonneg hv) (le_max_right α _) n)
    rw [← H0.tsum_eq]
    exact Summable.tsum_subtype_le (fun x : Fin n → ι => ∏ j, v (x j)) S h0 H0.summable
  have haρ := pow_le_pow_left₀ hα.le (le_max_left α (∑' i, v i)) n
  refine le_trans (norm_tsum_le_tsum_norm hY) ?_
  refine le_trans (hY.tsum_le_tsum hXY hSm) ?_
  rw [(hX.mul_left _).tsum_add hV,tsum_mul_left]
  change α^n * (∑' x, X x) + ∑' x, V x ≤ 2*ρ^n*(∑' x, X x)
  have hx : 1 ≤ ∑' x,X x := hS
  have h₁ := mul_le_mul_of_nonneg_right haρ (zero_le_one.trans hx)
  have h₂ := mul_le_mul_of_nonneg_left hx (pow_nonneg hρ.le n)
  linarith only [h₁,h₂,hVρ]

/-- The ratio estimate forces a strict pressure gap at any fixed tilt. -/
theorem log_rate_strict {x y : ℕ → ℝ} {a b ρ : ℝ}
    (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (h : ∀ n, x n ≤ 2*ρ^n*y n)
    (fx : Tendsto (fun n : ℕ => Real.log (x n) / n) atTop (𝓝 a))
    (fy : Tendsto (fun n : ℕ => Real.log (y n) / n) atTop (𝓝 b)) :
    a < b := by
  have h0 : Tendsto (fun n : ℕ => Real.log 2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := (h0.add (tendsto_const_nhds (x:=Real.log ρ))).add fy
  have H : a ≤ 0+Real.log ρ+b := by
    apply le_of_tendsto_of_tendsto fx hh
    filter_upwards [eventually_gt_atTop 0] with n hn
    have ht := Real.log_le_log (hx n) (h n)
    rw [Real.log_mul (by positivity) (hy n).ne',Real.log_mul (by norm_num)
      (pow_ne_zero _ hρ.ne'),Real.log_pow] at ht
    have hu := div_le_div_of_nonneg_right ht (by positivity : (0:ℝ) ≤ n)
    rw [add_div,add_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ)≠0)] at hu
    exact hu
  linarith only [H,Real.log_neg hρ hρ1]

end PeakCoeff
