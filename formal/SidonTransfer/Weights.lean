import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
namespace SidonTransfer.Weights
open Real

/-- Original shell weight, before a single normalising constant. -/
def raw (r : ℝ) (n : ℕ) : ℝ := 1/(((n:ℝ)+1)*(Real.log ((n:ℝ)+2))^r)

lemma raw_pos (r : ℝ) (n : ℕ) : 0 < raw r n := by
  have h : 0 < Real.log ((n:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  unfold raw; positivity

lemma anti {r : ℝ} (hr : 0 ≤ r) : Antitone (raw r) := by
  intro a b hab
  have h : 0 < log ((a:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  unfold raw
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

theorem summable {r : ℝ} (hr : 1 < r) : Summable (raw r) := by
  have hr0 : 0 ≤ r := by linarith
  apply (summable_condensed_iff_of_nonneg (fun n => (raw_pos r n).le)
    (fun _ _ _ h => anti hr0 h)).1
  apply (summable_nat_add_iff 1).1
  let g : ℕ → ℝ := fun n => ((Real.log 2)^r)⁻¹*(1/((n+1:ℕ):ℝ)^r)
  have gs : Summable g :=
    ((summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_rpow (p:=r)).2 hr)).mul_left _
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (raw_pos r _).le) _ gs
  intro n
  let m := n+1
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_succ n
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : (0:ℝ) < 2^m := by positivity
  have hL : (m:ℝ)*Real.log 2 ≤ Real.log ((2:ℝ)^m+2) := by
    rw [← Real.log_pow]; apply Real.log_le_log h2; linarith
  have hP := Real.rpow_le_rpow (mul_nonneg hm.le hlog.le) hL hr0
  rw [Real.mul_rpow hm.le hlog.le] at hP
  have hden : 0 < ((2:ℝ)^m+1)*Real.log ((2:ℝ)^m+2)^r := by
    have h := lt_of_lt_of_le (mul_pos hm hlog) hL
    positivity
  change (2:ℝ)^m * raw r (2^m) ≤ ((Real.log 2)^r)⁻¹*(1/(m:ℝ)^r)
  simp only [raw,Nat.cast_pow,Nat.cast_ofNat,mul_one_div]
  rw [inv_eq_one_div, div_div,mul_comm ((Real.log 2)^r),div_le_div_iff₀ hden (by positivity),one_mul]
  calc
    _ ≤ ((2:ℝ)^m+1)*((m:ℝ)^r*(Real.log 2)^r) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)

def c (r : ℝ) := 1/(32*(|∑' n, raw r n|+1))
def w (r : ℝ) (j : ℕ) := c r*raw r j
lemma c_pos (r : ℝ) : 0 < c r := by unfold c; positivity

theorem normalized {r : ℝ} (hr : 1 < r) :
    (∀ j, 0 < w r j) ∧ Antitone (w r) ∧
    ∀ j, ∑ n ∈ Finset.range j, w r n ≤ 1/16 := by
  have h := summable hr
  refine ⟨fun _ => mul_pos (c_pos _) (raw_pos _ _),fun a b hab =>
    mul_le_mul_of_nonneg_left (anti (by linarith : 0 ≤ r) hab) (c_pos r).le,?_⟩
  intro j
  simp only [w,← Finset.mul_sum]
  have hsum := h.sum_le_tsum (Finset.range j) (fun n _ => (raw_pos r n).le)
  have hpos : 0 ≤ ∑' n, raw r n := tsum_nonneg (fun n => (raw_pos r n).le)
  apply (mul_le_mul_of_nonneg_left hsum (c_pos r).le).trans
  unfold c
  rw [abs_of_nonneg hpos, one_div_mul_eq_div]
  apply (div_le_iff₀ (by positivity)).2
  linarith

open Filter Topology in
/-- Beyond a fixed initial segment, the paper's large-shell cutoff
`(j+1)^6` more than suffices for the affine phase argument. -/
theorem size_cutoff (r : ℝ) : ∀ᶠ j : ℕ in atTop,
    ((j:ℝ)+1)^2 ≤ ((j:ℝ)+1)^6 * w r j := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog := (isLittleO_log_rpow_rpow_atTop r (by norm_num : (0:ℝ)<1)).bound
      (by norm_num : (0:ℝ)<1)
  have hlog' := ht.eventually hlog
  have hc : 0 < c r := c_pos _
  have ht' : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hh := ht'.eventually_ge_atTop (2/(c r))
  filter_upwards [hlog',hh] with j hj hj'
  let g := (j:ℝ)+1
  let L := Real.log ((j:ℝ)+2)^r
  have hg : 1 ≤ g := by dsimp [g]; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hg0 : 0 < g := by linarith
  have hL : 0 < L := by
    have h : 0 < Real.log ((j:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    exact Real.rpow_pos_of_pos h _
  have hL' : L ≤ g+1 := by
    have e : |L| ≤ (j:ℝ)+2 := by
      simpa [L,Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+2)] using hj
    rw [abs_of_pos hL] at e
    dsimp [g]; linarith
  have hgC : 2 ≤ g*c r := (div_le_iff₀ hc).1 hj'
  change g^2 ≤ g^6*(c r*(1/(g*L)))
  rw [mul_one_div,←mul_div_assoc,le_div_iff₀ (mul_pos hg0 hL)]
  calc
    _ ≤ g^2*(g*(g+1)) := by gcongr
    _ ≤ g^4*2 := by nlinarith [mul_nonneg (by positivity : 0 ≤ g^3) (sub_nonneg.mpr hg)]
    _ ≤ g^4*(g*c r) := mul_le_mul_of_nonneg_left hgC (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ g^5*c r) (sub_nonneg.mpr hg)]

end SidonTransfer.Weights
