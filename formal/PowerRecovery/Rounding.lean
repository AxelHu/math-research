import PowerRecovery.Centers

/-! The same local inequality controls both the difference of rounded
nodes and the numerator for an arbitrary query in the allowed interval. -/

noncomputable section
namespace PowerRecovery.Grid

open Real

theorem abs_perturb {a b c d : ℝ} (ha : |a-b| ≤ 1) (hc : |c-d| ≤ 1) :
    |b-d| - 2 ≤ |a-c| := by
  rw [abs_sub_comm] at ha
  linarith only [abs_sub_le b a d,abs_sub_le a c d,ha,hc]

theorem local_bound {a b c d D x I : ℝ}
    (hab : |a-b| ≤ 1) (hcd : |c-d| ≤ 1)
    (hD : 1 ≤ D) (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hI : 0 ≤ I) (hgap : 1 ≤ 2*D*I) (ht : b*I = |b-d|) (hl : b*x = 64*D) :
    (a + 2*D) * I ≤ |a-c| * exp x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (abs_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (abs_perturb hab hcd) (by positivity))
  rw [← ht]
  have ha : a+2*D ≤ b+3*D := by linarith [le_abs_self (a-b)]
  have he := congrArg (fun r => r*I) hl
  dsimp only at he
  linarith only [mul_le_mul_of_nonneg_right ha hI,he,hgap,hx']

variable {n : ℕ} {D : ℝ}

def index (n : ℕ) (D : ℝ) (j : Fin (n+1)) := rounded (center n D j)

def nodes (n : ℕ) (D : ℝ) := param ∘ index n D

theorem node_approx (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D) (j : Fin (n+1)) :
    |nodes n D j - center n D j| ≤ 1 :=
  rounded_bounds (by linarith [center_lower hn hD (Nat.le_of_lt_succ j.isLt)])

theorem rounded_factor (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D)
    {j i : Fin (n+1)} (hij : i ≠ j) :
    (nodes n D j + 2*D) * ideal j i ≤
      |nodes n D j - nodes n D i| * exp (loss n j) := by
  obtain ⟨hp,hl⟩ := loss_bound hn (Nat.le_of_lt_succ j.isLt)
  refine local_bound (node_approx hn hD j) (node_approx hn hD i)
    (le_trans (by exact_mod_cast hn) hD) hp.le hl (ideal_nn _ _) ?_
    (ideal_eq hn hD _ _) (center_loss hn _ _)
  have h := gap hn (Nat.le_of_lt_succ i.isLt) (show i.val ≠ j.val from
    fun e => hij (Fin.ext e))
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hD (by norm_num)) (ideal_nn _ _))

end PowerRecovery.Grid
