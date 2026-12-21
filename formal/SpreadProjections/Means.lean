import SpreadProjections.Product

/-! Vector-valued conditional means on finite cells, including the product marginals. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


namespace Law

variable {Ω H V : Type*} [Fintype Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {m : ℕ} (μ : Law Ω)

def average (Y : Ω → V) : V := ∑ x, μ.w x • Y x

theorem average_const (z : V) : μ.average (fun _ => z) = z := by
  rw [average, ← sum_smul, μ.total, one_smul]

theorem average_sub (Y Z : Ω → V) :
    μ.average (fun x => Y x - Z x) = μ.average Y - μ.average Z := by
  simp only [average, smul_sub, sum_sub_distrib]

theorem average_smul (r : ℝ) (Y : Ω → V) :
    μ.average (fun x => r • Y x) = r • μ.average Y := by
  rw [average, average, smul_sum]
  exact sum_congr rfl fun x _ => smul_comm _ _ _

theorem average_by_label [Fintype H] (ℓ : Ω → H) (Y : H → V) :
    μ.average (fun x => Y (ℓ x)) = ∑ h, μ.mass (fun x => ℓ x = h) • Y h := by
  unfold average mass
  simp only [sum_smul, ite_smul, zero_smul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp

theorem tensor_marginal (ν : Fin m → Law Ω) (a : Fin m) (E : Ω → Prop) :
    (tensor ν).mass (fun x => E (x a)) = (ν a).mass E := by
  rw [mass_congr _ (B := fun x => ∀ b, b = a → E (x b)) (fun _ => by simp),
    tensor_rectangle _ (fun b x => b = a → E x)]
  calc
    _ = ∏ b, if a = b then (ν b).mass E else 1 := by
      refine prod_congr rfl fun b _ => ?_
      by_cases h : b = a
      · simp [h]
      · simp [h, Ne.symm h, mass_true]
    _ = _ := by simp

theorem tensor_average (ν : Fin m → Law Ω) (a : Fin m) (Y : Ω → V) :
    (tensor ν).average (fun x => Y (x a)) = (ν a).average Y := by
  rw [average_by_label (tensor ν) (fun x => x a) Y,
    show (ν a).average Y = _ from average_by_label (ν a) id Y]
  exact sum_congr rfl fun y _ => by rw [tensor_marginal ν a (fun x => x = y)]; rfl

theorem mass_of_mem (E : Ω → Prop) {x} (hx : 0 < μ.w x) (he : E x) : 0 < μ.mass E := by
  have hn (y) (_ : y ∈ (univ : Finset Ω)) : 0 ≤ if E y then μ.w y else 0 := by
    split
    · exact μ.nonneg y
    · exact le_rfl
  exact lt_of_lt_of_le (by simpa [he] using hx) (single_le_sum hn (mem_univ x))

theorem posterior_support {E : Ω → Prop} (he : 0 < μ.mass E) {y}
    (hy : 0 < (μ.posterior E).w y) : E y ∧ 0 < μ.w y := by
  have h := mul_pos he hy
  rw [posterior_weight] at h
  split at h
  next hh => exact ⟨hh,h⟩
  next => exact absurd h (lt_irrefl 0)

theorem average_near (Y : Ω → V) (z : V) (r : ℝ)
    (h : ∀ x, 0 < μ.w x → ‖Y x - z‖ ≤ r) :
    ‖μ.average Y - z‖ ≤ r := by
  have he : μ.average Y - z = μ.average (fun x => Y x - z) := by
    rw [average_sub _ Y (fun _ => z), average_const]
  rw [he, average]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, μ.w x * r := by
      refine sum_le_sum fun x _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (μ.nonneg x)]
      rcases (μ.nonneg x).eq_or_lt with hx | hx
      · rw [← hx, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h x hx) hx.le
    _ = r := by rw [← sum_mul, μ.total, one_mul]

def mean (ℓ : Ω → H) (Y : Ω → V) (a : H) : V :=
  (μ.posterior (fun x => ℓ x = a)).average Y

theorem near_mean (ℓ : Ω → H) (Y : Ω → V) {x} (hx : 0 < μ.w x) {r : ℝ}
    (hd : ∀ y, ℓ y = ℓ x → ‖Y y - Y x‖ ≤ r) :
    ‖μ.mean ℓ Y (ℓ x) - Y x‖ ≤ r := by
  apply average_near
  exact fun y hy => hd y (μ.posterior_support
    (μ.mass_of_mem (fun y => ℓ y = ℓ x) hx rfl) hy).1

end Law

end SpreadProjections
