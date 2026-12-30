module

public import OrderedPhases.Value
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Chordal estimates for the input and the terminal law
-/

noncomputable section

namespace OrderedPhases.Power

variable {X J D : Type*}

def chord (z : Circle) : ℝ := ‖(z : ℂ) - 1‖

theorem chord_eq (z : Circle) : chord z ^ 2 = 2 * (1 - (z : ℂ).re) := by
  rw [chord,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Circle.norm_coe]
  simp
  ring

theorem chord_div (z w : Circle) : chord (z * w⁻¹) = ‖(z : ℂ) - w‖ := by
  have he : ((z * w⁻¹ : Circle) : ℂ) - 1 = ((z : ℂ) - w) * (↑w⁻¹ : ℂ) := by
    rw [sub_mul,← Circle.coe_mul,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
  rw [chord,he,norm_mul,Circle.norm_coe,mul_one]

theorem chord_mul (z w : Circle) : chord (z*w) ≤ chord z + chord w := by
  have he : ((z * w : Circle) : ℂ) - 1 = ((z : ℂ) - 1) * w + ((w : ℂ) - 1) := by
    rw [Circle.coe_mul]
    ring
  rw [chord,he]
  exact (norm_add_le _ _).trans (by rw [norm_mul,Circle.norm_coe,mul_one]; exact le_rfl)

theorem chord_word (q : X → Circle) (w : Word X) {ζ : Circle} {d : ℝ}
    (h : ∀ x, ‖(q x : ℂ) - ζ‖ ≤ d) :
    chord (readWord q w) ≤ 2 * w.length * d := by
  induction w with
  | nil => simp [chord,readWord]
  | cons a w ih =>
    have he : chord (q a.1 * (q a.2)⁻¹) ≤ d+d := by
      rw [chord_div]
      have hh := norm_sub_le_of_le (h a.1) (h a.2)
      rwa [sub_sub_sub_cancel_right] at hh
    change chord (q a.1 * (q a.2)⁻¹ * readWord q w) ≤ _
    refine (chord_mul _ _).trans ((add_le_add he ih).trans ?_)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

variable [Fintype X] (μ : Law X) (q : X → Circle)

def mean := ∑ x, (μ.mass x : ℂ) * q x

theorem chord_sum : ∑ x, μ.mass x * chord (q x)^2 = 2 * (1 - (mean μ q).re) := by
  simp only [chord_eq,mean,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  simp_rw [show ∀ a b : ℝ, a * (2*(1-b)) = 2*(a-a*b) by intros; ring]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,μ.total]

theorem center : ∃ ζ : Circle,
    ∑ x, μ.mass x * ‖(q x : ℂ) - ζ‖^2 = 2 * (1 - ‖mean μ q‖) := by
  let ζ := Circle.exp (mean μ q).arg
  have hζ : (‖mean μ q‖ : ℂ) * (ζ : ℂ) = mean μ q := Complex.norm_mul_exp_arg_mul_I _
  have he : mean μ (fun x => q x * ζ⁻¹) = (‖mean μ q‖ : ℂ) := by
    calc
      _ = mean μ q * ((ζ⁻¹ : Circle) : ℂ) := by
        simp only [mean,Finset.sum_mul,Circle.coe_mul,mul_assoc]
      _ = _ := by
        conv_lhs => lhs; rw [← hζ]
        rw [mul_assoc,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,mul_one]
  refine ⟨ζ,?_⟩
  simpa only [he,Complex.ofReal_re,chord_div] using
    chord_sum μ (fun x => q x * ζ⁻¹)

theorem terminal {ν : ℝ} (hν : 0 < ν) (hm : ∀ x, ν ≤ μ.mass x) (w : Word X) :
    ν * chord (readWord q w)^2 ≤ (2 * w.length : ℝ)^2 * (2 * (1 - ‖mean μ q‖)) := by
  obtain ⟨ζ,hζ⟩ := center μ q
  let t := 2 * (1 - ‖mean μ q‖)
  have ht : 0 ≤ t := by
    unfold t
    rw [← hζ]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _))
  have h (x : X) : ‖(q x : ℂ) - ζ‖ ≤ Real.sqrt (t / ν) := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀' hν).mpr
    refine (mul_le_mul_of_nonneg_right (hm x) (sq_nonneg _)).trans ?_
    exact (Finset.single_le_sum (f := fun y => μ.mass y * ‖(q y : ℂ) - ζ‖^2)
      (fun y _ => mul_nonneg (μ.nonneg y) (sq_nonneg _)) (Finset.mem_univ x)).trans hζ.le
  have hh := pow_le_pow_left₀ (show 0 ≤ chord _ from norm_nonneg _) (chord_word q w h) 2
  apply (mul_le_mul_of_nonneg_left hh hν.le).trans
  rw [mul_pow,Real.sq_sqrt (div_nonneg ht hν.le),mul_left_comm,mul_div_cancel₀ _ hν.ne']

end OrderedPhases.Power
