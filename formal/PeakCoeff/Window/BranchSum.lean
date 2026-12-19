import PeakCoeff.Window.Extend

/-! The regularized sum along the alternating inverse orbit.
The first signed contact is h. Index n in Lean represents step n+1. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Set

def reference (h : ℝ) (n : ℕ) := (-1:ℝ)^n*h
def preimage (s : ℕ) (h x : ℝ) (n : ℕ) :=
  reference h n + (x+h)/(s:ℝ)^(n+1)

def summand (s : ℕ) (δ h x : ℝ) (n : ℕ) :=
  observable δ (preimage s h x n) - observable δ (reference h n)

def branchValue (s : ℕ) (δ h x : ℝ) :=
  -sin h*sin δ/2 + ∑' n : ℕ, summand s δ h x n

theorem reference_succ (h : ℝ) (n : ℕ) :
    reference h (n+1)=reference (-h) n := by
  unfold reference
  rw [pow_succ]
  ring

theorem preimage_succ (s : ℕ) (h x : ℝ) (n : ℕ) :
    preimage s h x (n+1)=preimage s (-h) (h+(x+h)/(s:ℝ)) n := by
  rw [preimage,preimage,reference_succ,show h+(x+h)/(s:ℝ)+ -h=(x+h)/(s:ℝ) by ring,
    div_div,←pow_succ']

theorem preimage_zero (s : ℕ) (h x : ℝ) :
    preimage s h x 0 = h+(x+h)/(s:ℝ) := by simp [preimage,reference]

theorem summand_bound (s : ℕ) (δ h x : ℝ) (n : ℕ) :
    |summand s δ h x n|≤|x+h|/(s:ℝ)^(n+1) := by
  refine (observable_bound δ _ _).trans ?_
  rw [preimage,add_sub_cancel_left,abs_div,abs_of_nonneg (by positivity : 0≤(s:ℝ)^(n+1))]

theorem summand_diff (s : ℕ) (δ h x y : ℝ) (n : ℕ) :
    |summand s δ h x n-summand s δ h y n| ≤ |x-y|/(s:ℝ)^(n+1) := by
  rw [summand,summand,sub_sub_sub_cancel_right]
  refine (observable_bound δ _ _).trans ?_
  rw [preimage,preimage,add_sub_add_left_eq_sub,←sub_div,add_sub_add_right_eq_sub,abs_div,
    abs_of_nonneg (by positivity : 0≤(s:ℝ)^(n+1))]

theorem switching_series (s : ℕ) (δ : ℝ) :
    branchValue s δ (contact s) (-contact s) = -sin (contact s)*sin δ/2 := by
  have he (n : ℕ) : summand s δ (contact s) (-contact s) n = 0 := by
    simp [summand,preimage]
  simp [branchValue,he]

variable {s : ℕ} (hs : 3≤s)
include hs

theorem geo_sum (c : ℝ) :
    HasSum (fun n : ℕ => c/(s:ℝ)^(n+1)) (rate s*c) := by
  have hp := positive hs
  have ht := large hs
  have hd := sub_pos.mpr ht
  have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hp.le)
    (inv_lt_one_of_one_lt₀ ht)).mul_left (c/(s:ℝ))
  convert hg using 1
  · funext n
    rw [pow_succ',←div_div,inv_pow,←div_eq_mul_inv]
  · unfold rate
    field_simp

theorem sum_exists (δ h x : ℝ) : Summable (summand s δ h x) := by
  refine (geo_sum hs |x+h|).summable.of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs]
  exact summand_bound _ _ _ _ _

theorem value_lip (δ h : ℝ) : SmallLip s (branchValue s δ h) := by
  intro x y
  rw [branchValue,branchValue,add_sub_add_left_eq_sub,
    ←(sum_exists hs δ h x).tsum_sub (sum_exists hs δ h y),←Real.norm_eq_abs]
  have hs' : Summable (fun n => ‖summand s δ h x n - summand s δ h y n‖) :=
    ((sum_exists hs δ h x).sub (sum_exists hs δ h y)).norm
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  have hg := geo_sum hs |x-y|
  rw [←hg.tsum_eq]
  exact hs'.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact summand_diff _ _ _ _ _ _)
    hg.summable

theorem recursion (δ h x : ℝ) (hh : cos h=cos (contact s)) :
    branchValue s δ h x =
      candidate δ (branchValue s δ (-h)) (h+(x+h)/(s:ℝ))-mean s δ := by
  have he (n : ℕ) : summand s δ h x (n+1)=summand s δ (-h) (h+(x+h)/(s:ℝ)) n := by
    rw [summand,summand,reference_succ,preimage_succ]
  rw [branchValue,(sum_exists hs δ h x).tsum_eq_zero_add]
  simp only [he]
  rw [summand,preimage_zero,show reference h 0=h by simp [reference],
    candidate,branchValue,sin_neg,mean,show observable δ h=cos (h+δ) by rfl,cos_add h δ,hh]
  ring

end PeakWindow
