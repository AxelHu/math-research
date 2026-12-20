import FiniteHeightDeficit.Chord
import TwoIndicators.Stationary

/-!
The intercept recursion for the product mesh. Each node is in the
positive dual unit ball even though the knot locations are prescribed.
-/

noncomputable section
namespace FiniteHeightDeficit
open TwoIndicators

variable {p q a b x y : ℝ} {t : ℕ → ℝ}

def intercept (q : ℝ) (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => horizontal q (t 0)
  | j + 1 => intercept q t j - knot q (t j) (t (j+1)) *
          (vertical q (t (j+1)) - vertical q (t j))

theorem horizontal_lower (hq : 1 < q) (ha : 0 < a) :
    1 - a^q / q ≤ horizontal q a := by
  have hq0 : 0 < q := by linarith
  have hp := Real.rpow_pos_of_pos ha q
  have hc := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ a^q by linarith) (inv_pos.mpr hq0).le (inv_le_one_of_one_le₀ hq.le)
  rw [horizontal,radius,base,one_mul,Real.rpow_neg (by positivity)]
  rw [inv_mul_eq_div] at hc
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) hc |>.trans_eq (one_div _))
  rw [le_div_iff₀ (by positivity : 0 < 1 + a^q/q)]
  nlinarith only [sq_nonneg (a^q/q)]

theorem intercept_bounds (hq : 1 < q) (ht : ∀ j, 0 < t j)
    (hi : StrictMono t) (j : ℕ) :
    1 - (t j)^q/q ≤ intercept q t j ∧ intercept q t j ≤ horizontal q (t j) := by
  induction j with
  | zero => exact ⟨horizontal_lower hq (ht 0),le_rfl⟩
  | succ j ih =>
    rw [intercept]
    have hab := hi (Nat.lt_succ_self j)
    constructor
    · linarith only [ih.1,knot_cost hq (ht j) hab]
    · linarith only [ih.2,knot_step hq (ht j) hab]

theorem line_bound (hpq : p.HolderConjugate q) (ht : ∀ j, 0 < t j)
    (hi : StrictMono t) {j : ℕ} (hj : t j ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < intercept q t j ∧
    intercept q t j * x + vertical q (t j) * y ≤ gauge p x y := by
  have hh := hpq.symm
  have b := intercept_bounds hh.lt ht hi j
  have h₁ : 0 < intercept q t j := by
    refine lt_of_lt_of_le (sub_pos.mpr ?_) b.1
    rw [div_lt_one hh.pos]
    exact (Real.rpow_le_one (ht j).le hj hh.pos.le).trans_lt hh.lt
  have h₂ : Arc q (horizontal q (t j)) (vertical q (t j)) := radius_arc hh.pos (ht j)
  refine ⟨h₁,?_⟩
  rw [mul_comm (intercept q t j),mul_comm (vertical q (t j))]
  exact two_holder_unit hpq hx hy h₁.le h₂.2.1.le
    ((add_le_add_left (Real.rpow_le_rpow h₁.le b.2 hh.pos.le) _).trans_eq h₂.2.2)

def line (q : ℝ) (t : ℕ → ℝ) (j : ℕ) (x y : ℝ) : ℝ :=
  intercept q t j * x + vertical q (t j) * y

theorem line_step (q : ℝ) (t : ℕ → ℝ) (j : ℕ) (x y : ℝ) :
    line q t (j+1) x y - line q t j x y =
      (vertical q (t (j+1)) - vertical q (t j)) *
        (y - knot q (t j) (t (j+1)) * x) := by
  rw [line,line,intercept]
  ring

theorem increasing_knots (hq : 1 < q) (ht : ∀ j, 0 < t j) (hi : StrictMono t) :
    StrictMono (fun j => knot q (t j) (t (j+1))) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [← power_chord hq,← power_chord hq]
  have h := (powerCurve hq).adjacent hq (ht j)
    (hi (Nat.lt_succ_self j)) (hi (Nat.lt_succ_self (j+1)))
  exact h.1.trans h.2

end FiniteHeightDeficit
