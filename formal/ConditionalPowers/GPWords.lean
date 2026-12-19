import GaussianPins.Small
import GaussianPins.Mass
import Mathlib.Tactic

/-! Normalized prefix coordinates for the 169-map planar law.
Subtracting the all-zero address makes concatenation exactly additive. -/

noncomputable section
namespace ConditionalPowers.GPWords

open GaussianPins Set

abbrev Letter := Fin 169
abbrev Stream := ℕ → Letter
abbrev Word (n : ℕ) := Fin n → Letter

def scale (n : ℕ) : ℝ := 125^n
def spin (n : ℕ) : Circle := tiny.unit⁻¹ ^ n
def zeroPoint : ℂ := tiny.code (fun _ => 0)
def point {n : ℕ} (w : Word n) : ℂ := tiny.code (fill w) - zeroPoint
def value (v : Circle) {n : ℕ} (w : Word n) : ℝ := scale n * project v (point w)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem scale_one (n : ℕ) : 1 ≤ scale n := one_le_pow₀ (by norm_num)
theorem scale_add (n m : ℕ) : scale (n+m) = scale n * scale m := pow_add _ _ _
theorem spin_add (n m : ℕ) : spin (n+m) = spin n * spin m := pow_add _ _ _
theorem size (n : ℕ) : Fintype.card (Word n) = 169^n := by simp [Word,Letter]

private def suffix (n : ℕ) (x : Stream) : Stream := fun j => x (n+j)

private theorem tail_diff (n : ℕ) (x y : Stream) (h : ∀ j < n, x j = y j) :
    tiny.code x - tiny.code y = tiny.b⁻¹^n *
      (tiny.code (suffix n x) - tiny.code (suffix n y)) := by
  induction n generalizing x y with
  | zero =>
    have e (z : Stream) : suffix 0 z = z := by funext j; simp [suffix]
    rw [e x,e y,pow_zero,one_mul]
  | succ n ih =>
    have e (z : Stream) : suffix n (fun j => z (j+1)) = suffix (n+1) z := by
      funext j
      simp [suffix,Nat.succ_add]
    rw [tiny.shift x,tiny.shift y,h 0 (Nat.succ_pos _),System.step,System.step,
      add_sub_add_left_eq_sub,← mul_sub,
      ih _ _ (fun j hj => h (j+1) (by omega)),e x,e y,pow_succ',mul_assoc]

variable {n m : ℕ}

theorem append (x : Word n) (u : Word m) :
    point (Fin.append x u) = point x + tiny.b⁻¹^n * point u := by
  have pre (j : ℕ) (hj : j < n) : fill (Fin.append x u) j = fill x j := by
    rw [fill,dif_pos (show j < n+m by omega),fill,dif_pos hj]
    exact Fin.append_left x u ⟨j,hj⟩
  have post : suffix n (fill (Fin.append x u)) = fill u := by
    funext j
    change fill (Fin.append x u) (n+j) = fill u j
    by_cases hj : j < m
    · rw [fill,dif_pos (show n+j < n+m by omega),fill,dif_pos hj]
      exact Fin.append_right x u ⟨j,hj⟩
    rw [fill,dif_neg (show ¬n+j < n+m by omega),fill,dif_neg hj]
  have empty : suffix n (fill x) = (fun _ => 0) := by
    funext j
    change fill x (n+j) = 0
    rw [fill,dif_neg (by omega)]
  have h := tail_diff n _ _ pre
  rw [post,empty] at h
  unfold point zeroPoint
  rw [← h]
  ring

theorem difference (v : Circle) (x y : ℂ) :
    project v (x-y) = project v x - project v y := by
  simp only [project,mul_sub,Complex.sub_re]

theorem projection_le (v : Circle) (x : ℂ) : |project v x| ≤ ‖x‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Circle.norm_coe,one_mul]

theorem bounded (x : Word n) : ‖point x‖ ≤ 25 := by
  have h := tiny.prefix_bound 0 (fill x) (fun _ => 0) (by simp)
  rw [pow_zero,inv_one,one_mul,Complex.dist_eq] at h
  exact h.trans (by norm_num [System.diamBound,tiny])

theorem gap (x y : Word (n+1)) (h : x 0 ≠ y 0) : 1/2 ≤ ‖point x - point y‖ := by
  have ne : fill x 0 ≠ fill y 0 := by simpa [fill] using h
  rw [point,point,sub_sub_sub_cancel_right,← Complex.dist_eq,tiny.shift (fill x),
    tiny.shift (fill y)]
  exact tiny.first_gap tiny_spaced ne (mem_range_self _) (mem_range_self _)

theorem base (n : ℕ) : tiny.b⁻¹^n = ((scale n)⁻¹ : ℝ) * (spin n : ℂ) := by
  rw [tiny.linear_part,mul_pow,spin,Circle.coe_pow,← Complex.ofReal_pow,inv_pow]
  rfl

theorem value_append (v : Circle) (x : Word n) (u : Word m) :
    value v (Fin.append x u) =
      scale m * value v x + value (v * spin n) u := by
  have e : (v : ℂ) * (tiny.b⁻¹^n * point u) =
      ((scale n)⁻¹ : ℝ) * ((↑(v * spin n) : ℂ) * point u) := by
    rw [base,Circle.coe_mul]
    ring
  unfold value project
  rw [append,mul_add,e,Complex.add_re,Complex.re_ofReal_mul,scale_add]
  have hn := (scale_pos n).ne'
  field_simp

theorem value_bound (v : Circle) (x : Word n) : |value v x| ≤ 25 * scale n := by
  rw [value,abs_mul,abs_of_pos (scale_pos n),mul_comm]
  exact mul_le_mul_of_nonneg_right ((projection_le v _).trans (bounded x)) (scale_pos n).le

end ConditionalPowers.GPWords
