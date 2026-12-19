import PeakCoeff.Window.Join
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! The two real series that determine the boundary angle. Index zero
corresponds to the first inverse step at the left endpoint. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Set

def q (s n : ℕ) := reference (-contact s) n
def width (s n : ℕ) := 2*contact s/(s:ℝ)^(n+1)
def jumpCos (s n : ℕ) := cos (q s n) - cos (q s n-width s n)
def jumpSin (s n : ℕ) := sin (q s n) - sin (q s n-width s n)

def A (s : ℕ) := ∑' n : ℕ, jumpCos s n
def B (s : ℕ) := sin (contact s) + ∑' n : ℕ, jumpSin s n
def threshold (s : ℕ) := arctan (A s / B s)
def balance (s : ℕ) (δ : ℝ) := A s*cos δ - B s*sin δ

theorem q_abs (s n : ℕ) : |q s n|=contact s := by
  simp [q,reference,abs_mul,abs_pow,abs_of_pos (contact_pos s)]

theorem q_even (s k : ℕ) : q s (2*k) = -contact s := by
  simp [q,reference,pow_mul]

theorem q_odd (s k : ℕ) : q s (2*k+1) = contact s := by
  simp [q,reference,pow_succ,pow_mul]

theorem at_switch (s n : ℕ) :
    preimage s (-contact s) (-contact s) n=q s n-width s n := by
  rw [preimage,q,width]
  ring

variable {s : ℕ} (hs : 3≤s)
include hs

theorem width_pos (n : ℕ) : 0<width s n := by
  have hp := positive hs
  have ha := contact_pos s
  unfold width
  positivity

theorem width_step (n : ℕ) : width s (n+1)<width s n := by
  have hp := positive hs
  have ha := contact_pos s
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (pow_lt_pow_right₀ (large hs) (Nat.lt_succ_self _))

theorem width_bound (n : ℕ) : width s n ≤ (2/3)*contact s := by
  have hm := antitone_nat_of_succ_le (f:=width s) (fun i => (width_step hs i).le)
  apply (hm (Nat.zero_le n)).trans
  rw [width,zero_add,pow_one,div_le_iff₀ (positive hs)]
  nlinarith only [real_base hs,contact_pos s]

theorem width_sum : HasSum (width s) (rate s*(2*contact s)) :=
  geo_sum hs (2*contact s)

theorem cos_bound (n : ℕ) : |jumpCos s n| ≤ width s n := by
  refine (abs_cos_sub_cos_le _ _).trans ?_
  rw [sub_sub_cancel,abs_of_pos (width_pos hs n)]

theorem sin_bound (n : ℕ) : |jumpSin s n| ≤ width s n := by
  refine (abs_sin_sub_sin_le _ _).trans ?_
  rw [sub_sub_cancel,abs_of_pos (width_pos hs n)]

theorem cos_summable : Summable (jumpCos s) :=
  (width_sum hs).summable.of_norm_bounded (fun i => by rw [Real.norm_eq_abs]; exact cos_bound hs i)

theorem sin_summable : Summable (jumpSin s) :=
  (width_sum hs).summable.of_norm_bounded (fun i => by rw [Real.norm_eq_abs]; exact sin_bound hs i)

theorem jumpSin_pos (n : ℕ) : 0<jumpSin s n := by
  have hq := abs_le.mp (q_abs s n).le
  have ht := width_bound hs n
  have ha := contact_le hs
  have hp := width_pos hs n
  apply sub_pos.mpr
  apply strictMonoOn_sin
  · constructor <;> linarith [pi_pos]
  · constructor <;> linarith [pi_pos]
  · linarith

theorem B_lower : sin (contact s) < B s :=
  lt_add_of_pos_right _ ((sin_summable hs).tsum_pos (fun i => (jumpSin_pos hs i).le)
    0 (jumpSin_pos hs 0))

theorem B_pos : 0<B s :=
  (sin_pos_of_pos_of_lt_pi (contact_pos s)
    (by linarith [contact_le hs,pi_pos])).trans (B_lower hs)

theorem switch_difference (δ : ℝ) :
    branchValue s δ (contact s) (-contact s) -
      branchValue s δ (-contact s) (-contact s) = balance s δ := by
  have h (n : ℕ) : summand s δ (-contact s) (-contact s) n =
      jumpSin s n*sin δ-jumpCos s n*cos δ := by
    rw [summand,at_switch,observable,observable,←q,cos_add,cos_add,jumpSin,jumpCos]
    ring
  rw [switching_series,branchValue,sin_neg]
  simp only [h]
  rw [((sin_summable hs).mul_right _).tsum_sub ((cos_summable hs).mul_right _),
    tsum_mul_right,tsum_mul_right,balance,A,B]
  ring

end PeakWindow
