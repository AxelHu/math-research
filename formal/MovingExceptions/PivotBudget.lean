import MovingExceptions.StoppingBudget

/-! At depth j the pivot is p/2^j, so exactly m*2^j bins suffice.
The sum of the costs is bounded independently of the stopping depth K. -/
noncomputable section
namespace MovingExceptions.Strips
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B r t s p δ β A ρ : ℝ} {m K : ℕ}

def level (S : Set E) (J : Submodule ℝ E) (B r p : ℝ) (j : ℕ) : Prop :=
  Pivot S B (p/(2:ℝ)^j) r J

def cost (m K : ℕ) (β : ℝ) (G : ℕ → Prop) : ℝ :=
  (m:ℝ)^β * budget K ((2:ℝ)^β) G

def loss (m : ℕ) (β A ρ : ℝ) : ℝ :=
  (m:ℝ)^β * (1 + (2:ℝ)^β*A*(1/(1-2^β*ρ)))

theorem loss_ge_one (hm : 1 ≤ m) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hr : 2^β*ρ < 1) : 1 ≤ loss m β A ρ := by
  have hpos := sub_pos.mpr hr
  apply one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast hm) hβ)
  exact le_add_of_nonneg_right (by positivity)

theorem dyadic_step (S : Set E) (J : Submodule ℝ E)
    (hm : 1 ≤ m) (hp : 0 < p) (hβ : 0 ≤ β) (hd : 0 ≤ δ)
    (hbins : B*t+r < (m:ℝ)*(p*s)) (hK : 1 ≤ δ*((m:ℝ)*2^K)) :
    StepBound S J B r t s δ β (cost m K β (level S J B r p)) := by
  let G := level S J B r p
  refine ⟨one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by exact_mod_cast hm) hβ) (budget_one G (by positivity)),?_⟩
  obtain ⟨j,_,hj,hc⟩ := first_success (K:=K) G (show 0 ≤ (2:ℝ)^β by positivity)
  have hbound : ((m:ℝ) * 2^j)^β ≤ cost m K β G := by
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul
      (by norm_num : (0:ℝ) ≤ 2),mul_comm (j:ℝ),Real.rpow_mul_natCast (by norm_num)]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  rcases hj with rfl | hj
  · left
    have h := Real.one_le_rpow hK hβ
    rw [Real.mul_rpow hd (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hd _))
  right
  refine ⟨m*2^j,p/2^j,by positivity,?_,hj,?_⟩
  · push_cast
    convert hbins using 1
    field_simp
  · push_cast
    exact hbound

variable {ι : Type*} [Fintype ι]

theorem cost_le (w : ι → ℝ) (hsum : ∑ i, w i ≤ 1) (G : ι → ℕ → Prop)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (h : 2^β*ρ < 1)
    (hbad : ∀ j < K, ∑ i, w i * miss (G i j) ≤ A*ρ^j) (m : ℕ) :
    ∑ i, w i * cost m K β (G i) ≤ loss m β A ρ := by
  simp_rw [cost,mul_left_comm (w _) ((m:ℝ)^β),← mul_sum]
  exact mul_le_mul_of_nonneg_left (budget_mean w hsum G (by positivity) hA hρ h hbad)
    (by positivity)

end MovingExceptions.Strips
