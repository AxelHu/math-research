import ThreeIndicators.Finite

/-! The seven positive maximizing masses at equal costs. -/

noncomputable section
namespace ThreeIndicators

def g₁ := Real.sqrt 3
def g₂ := 3*Real.sqrt 2 - 2*Real.sqrt 3
def g₃ := 3 - 3*Real.sqrt 2 + Real.sqrt 3

def optimal (k : ℝ) : Masses :=
  let a := k*g₃
  let b := k*(g₂-g₃)
  ⟨a,a,a,b,b,b,k*(g₁-2*g₂+g₃)⟩

theorem gain_sum : g₁^2+g₂^2+g₃^2 = gain := by
  have h₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₃ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold g₁ g₂ g₃ gain
  linear_combination 18*h₂+6*h₃

theorem gain_pos : 0 < gain := by
  rw [← gain_sum]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (pow_pos (by unfold g₁; positivity) _) (sq_nonneg _)) (sq_nonneg _)

theorem masses_positive : 0 < g₃ ∧ 0 < g₂-g₃ ∧ 0 < g₁-2*g₂+g₃ := by
  unfold g₁ g₂ g₃
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [bounds_two.1,bounds_two.2,bounds_three.1,bounds_three.2]

theorem pairRoot_diag {x : ℝ} (hx : 0 < x) : pairRoot x x = x*Real.sqrt 2 := by
  have h := pair_scale hx 1 1
  have h₁ : pairRoot 1 1 = Real.sqrt 2 := by norm_num [pairRoot]
  simpa only [mul_one,h₁] using h

theorem tripleRoot_diag {x : ℝ} (hx : 0 < x) : tripleRoot x x x = x*Real.sqrt 3 := by
  have h := triple_scale hx 1 1 1
  have h₁ : tripleRoot 1 1 1 = Real.sqrt 3 := by norm_num [tripleRoot]
  simpa only [mul_one,h₁] using h

def moment (p q r : Loads) : ℝ :=
  2*g₁*(p.front+q.front+r.front) +
    g₂*(p.next+p.alt+q.next+q.alt+r.next+r.alt) + 2*g₃*(p.back+q.back+r.back)

theorem score_moment {x : ℝ} (hx : 0 < x) (m : Masses) :
    moment (loads x x x m) (loads x x x m.rotate) (loads x x x m.rotate.rotate) =
      6*score x x x m := by
  simp only [moment,loads,Masses.rotate,score,pairRoot_diag hx,tripleRoot_diag hx,g₁,g₂,g₃]
  ring

theorem loads_optimal (x k : ℝ) : loads x x x (optimal k) =
    ⟨x*k*g₁,x*k*g₂,x*k*g₂,x*k*g₃⟩ := by
  simp only [loads,optimal,Loads.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem rotate_optimal (k : ℝ) : (optimal k).rotate = optimal k := rfl

theorem score_optimal {x : ℝ} (hx : 0 < x) (k : ℝ) :
    score x x x (optimal k) = x*k*gain := by
  have h := score_moment hx (optimal k)
  simp only [rotate_optimal,loads_optimal,moment] at h
  rw [← gain_sum]
  linarith only [h]

theorem optimal_cost (x k : ℝ) : (x*k*g₁)^2+(x*k*g₂)^2+(x*k*g₃)^2 = (x*k)^2*gain := by
  rw [← gain_sum]
  ring

theorem optimal_assignments (x k : ℝ) :
    assignmentBound ((x*k)^2*gain) x x x (optimal k) := by
  simp only [assignmentBound,rotate_optimal,loads_optimal]
  constructor <;> exact (optimal_cost x k).le

theorem score_eq_gain {x k : ℝ} (hx : 0 < x) (hk : 0 < k) :
    (score x x x (optimal k))^2 / ((x*k)^2*gain) = gain := by
  have := gain_pos
  rw [score_optimal hx]
  field_simp

end ThreeIndicators
