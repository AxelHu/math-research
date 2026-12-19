import PeakCoeff.Window.ReverseCycle

/-! True odd periodic orbits approximating the inverse trajectory
through the cut. The Lipschitz bound for their *total* reward is
uniform in the period. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Filter Topology Finset

def oddLength (k : ℕ) := 2*k+1
def amplitude (s k : ℕ) :=
  2*contact s/(1-((s:ℝ)⁻¹)^oddLength k)
def deficit (s : ℕ) (δ : ℝ) (k : ℕ) (u : ℝ) :=
  (oddLength k:ℝ)*mean s δ - total δ (oddLength k) (strand s u)

theorem long_odd : Tendsto oddLength atTop atTop := by
  exact tendsto_atTop_mono (fun n => by unfold oddLength; omega : ∀ n, n≤oddLength n) tendsto_id

theorem strand_shift (s : ℕ) (u : ℝ) (n : ℕ) :
    strand s u (n+1)=q s n-u/(s:ℝ)^(n+1) := by rw [strand,reference_succ,q]

theorem odd_reward (s : ℕ) (δ : ℝ) (k : ℕ) :
    ∑ i ∈ range (oddLength k), observable δ (q s i) =
      (oddLength k:ℝ)*mean s δ + sin (contact s)*sin δ := by
  induction k with
  | zero =>
    simp only [oddLength,mul_zero,zero_add,sum_range_one,show q s 0 = -contact s from
      q_even s 0,observable,cos_add,cos_neg,sin_neg,mean,Nat.cast_one,one_mul]
    ring
  | succ k ih =>
    rw [show oddLength (k+1) = 2*(k+1)+1 by rfl,sum_range_succ,q_even,
      show 2*(k+1) = 2*k+1+1 by omega,sum_range_succ,q_odd]
    change (∑ i ∈ range (oddLength k), observable δ (q s i)) + _ + _ = _
    rw [ih,observable,observable,cos_add,cos_add,cos_neg,sin_neg]
    unfold oddLength mean
    push_cast
    ring

theorem ideal_deficit (s : ℕ) (δ : ℝ) (k : ℕ) :
    deficit s δ k (2*contact s) = -sin (contact s)*sin δ -
      ∑ n ∈ range (oddLength k), summand s δ (-contact s) (-contact s) n := by
  have he (n : ℕ) : summand s δ (-contact s) (-contact s) n =
      observable δ (strand s (2*contact s) (n+1))-observable δ (q s n) := by
    rw [summand,at_switch,strand_shift,width,q]
  unfold deficit total
  simp only [he]
  rw [sum_sub_distrib,odd_reward]
  ring

variable {s : ℕ} (hs : 3≤s)
include hs

theorem amplitude_limit :
    Tendsto (amplitude s) atTop (𝓝 (2*contact s)) := by
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (positive hs).le)
    (inv_lt_one_of_one_lt₀ (large hs))).comp long_odd
  have hh := (tendsto_const_nhds (x:=2*contact s)).div (hz.const_sub 1)
    (by norm_num : (1:ℝ)-0≠0)
  simpa only [sub_zero,div_one] using hh

theorem odd_cycle (k : ℕ) : Cycle s (oddLength k) (strand s (amplitude s k)) := by
  refine ⟨?_,fun n _ => strand_step hs _ _⟩
  have hl := pow_lt_one₀ (inv_nonneg.mpr (positive hs).le)
    (inv_lt_one_of_one_lt₀ (large hs)) (show oddLength k≠0 by unfold oddLength; omega)
  have he : amplitude s k * (1-((s:ℝ)⁻¹)^oddLength k)=2*contact s :=
    div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
  have hr : reference (contact s) (oddLength k)= -contact s := by
    rw [oddLength,reference_succ,←q,q_even]
  rw [strand,strand,hr,reference,pow_zero,pow_zero,one_mul,div_one,div_eq_mul_inv,←inv_pow]
  linarith only [he]

theorem deficit_lip (δ : ℝ) (k : ℕ) (u v : ℝ) :
    |deficit s δ k u - deficit s δ k v| ≤ rate s*|u-v| := by
  rw [deficit,deficit,sub_sub_sub_cancel_left,total,total,←sum_sub_distrib]
  have hg := geo_sum hs |u-v|
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (sum_le_sum (g:=fun n : ℕ => |u-v|/(s:ℝ)^(n+1)) ?_) ?_)
  · intro n _
    refine (observable_bound δ _ _).trans ?_
    rw [strand,strand,sub_sub_sub_cancel_left,←sub_div,abs_div,
      abs_of_nonneg (by positivity : 0≤(s:ℝ)^(n+1))]
  · rw [←hg.tsum_eq]
    exact hg.summable.sum_le_tsum _ (fun n _ => by positivity)

end PeakWindow
