import SeparatedIndicators.Hinge

/-!
All tags and test rows are indexed by arbitrary finite types.
No positivity of the rewards is needed for weak duality.
-/

noncomputable section
namespace SeparatedIndicators.Cubic
open Finset

variable {A J : Type*} [Fintype A] [Fintype J]

theorem weak_dual (μ R : A → ℝ) (p : J → A → ℝ) (v y : J → ℝ) (l : ℝ)
    (hm : ∀ a, 0 ≤ μ a) (hm' : ∑ a, μ a ≤ 1)
    (hl : 0 ≤ l) (hv : ∀ j, 0 ≤ v j)
    (hp : ∀ j, ∑ a, μ a * hinge (p j a) (y j) ≤ call (y j))
    (hd : ∀ a, R a ≤ l + ∑ j, v j * hinge (p j a) (y j)) :
    ∑ a, μ a * R a ≤ l + ∑ j, v j * call (y j) := by
  calc
    _ ≤ ∑ a, μ a * (l + ∑ j, v j * hinge (p j a) (y j)) := by
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hd a) (hm a)
    _ = (∑ a, μ a) * l + ∑ j, v j * (∑ a, μ a * hinge (p j a) (y j)) := by
      simp only [mul_add, mul_sum, sum_add_distrib, sum_mul]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => mul_left_comm _ _ _
    _ ≤ _ := by
      exact add_le_add (mul_le_of_le_one_left hl hm')
        (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j) (hv j))

theorem draw_cost (μ b p : A → ℝ) (y : ℝ)
    (hb : ∀ a, 0 ≤ b a) (hu : ∀ a, b a ≤ μ a)
    (he : y = 1 - ∑ a, b a)
    (h : ∑ a, μ a * hinge (p a) y ≤ call y) :
    y^2 - 1 + 2 * ∑ a, b a * p a ≤ 0 := by
  have hi : ∑ a, b a * p a ≤ (∑ a, b a) * y + ∑ a, μ a * hinge (p a) y := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    have hl := mul_le_mul_of_nonneg_left (show p a-y ≤ hinge (p a) y from le_max_left _ _) (hb a)
    have hr := mul_le_mul_of_nonneg_right (hu a) (hinge_nonneg (p a) y)
    linarith only [hl,hr]
  have hj := hi.trans (add_le_add_right h ((∑ a, b a) * y))
  rw [show ∑ a, b a = 1-y by linarith only [he]] at hj
  unfold call at hj
  linarith only [hj]

theorem tag_slack {m e b y : ℝ} (hm : 0 ≤ m)
    (he : e ≤ (1-m)*call y) (hb : b ≤ call y) : m*b+e ≤ call y := by
  linarith only [mul_le_mul_of_nonneg_left hb hm, he]

theorem prefix_repair {c W t : ℝ} (ht : t ≤ 1)
    (he : W - cap c ≤ t*c^2/2) : (1-t)*W ≤ cap ((1-t)*c) := by
  unfold cap at he ⊢
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht)]

theorem baseline_cost (u x β q s v : ℝ)
    (hb : q*β = s + x*v) :
    q*((x*u+β*u^2)^2-(x*u)^2) =
      u^3*(2*x*s+2*x^2*v) + q*β^2*u^4 := by
  linarith only [congrArg (fun t : ℝ => 2*x*u^3*t) hb]

theorem rare_cost (u x y ρ : ℝ) :
    u*ρ*((x*u*y)^2-(x*u)^2) + u^3*(2*x^2*ρ*(1-y)) = u^3*x^2*ρ*(1-y)^2 := by
  ring

theorem lift_cost (u x β q s : ℝ) (ρ y : J → ℝ)
    (hb : q*β = s + x*∑ j, ρ j*(1-y j)) :
    q*((x*u+β*u^2)^2-(x*u)^2) + ∑ j, u*ρ j*((x*u*y j)^2-(x*u)^2) =
      u^3*(2*x*s + x^2*∑ j, ρ j*(1-y j)^2) + q*β^2*u^4 := by
  rw [baseline_cost u x β q s _ hb]
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun j (_ : j ∈ (univ : Finset J)) => rare_cost u x (y j) (ρ j))
  rw [sum_add_distrib] at he
  simp only [mul_add, mul_sum]
  simp only [mul_assoc] at he ⊢
  linarith only [he]

end SeparatedIndicators.Cubic
