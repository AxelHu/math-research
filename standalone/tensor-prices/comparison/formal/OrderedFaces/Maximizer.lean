module

public import OrderedFaces.Distance

@[expose] public section

/-!
# Circle-valued maximizers

At one player, grouping all rows by the observed letter turns the
payoff into a sum of scalar products. Rotating each summand to the
positive real axis gives a circle-valued best response. No atom
of the input law is required to have positive mass here.
-/

noncomputable section
namespace OrderedPhases.Power.Faces

variable {X J D : Type} [Fintype X] [Fintype J] [Fintype D]
  (L : J → X → D) (μ : Law X) (q : X → Circle)

private theorem align (z : ℂ) : ∃ u : Ball, ‖u.val‖ = 1 ∧ z * u.val = ↑‖z‖ := by
  let a := Circle.exp z.arg
  have h : (‖z‖ : ℂ) * a = z := by
    rw [show a = Circle.exp z.arg from rfl, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨⟨↑(a⁻¹), by simp⟩, Circle.norm_coe _, ?_⟩
  change z * ((a⁻¹ : Circle) : ℂ) = _
  calc
    _ = (‖z‖ : ℂ) * a * ((a⁻¹ : Circle) : ℂ) := by rw [h]
    _ = _ := by rw [mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, mul_one]

private theorem respond [DecidableEq J] (f : J → D → Ball) (a : J) :
    ∃ g : D → Ball, (∀ d, ‖(g d).val‖ = 1) ∧
      ∃ r : ℝ, ‖payoff L μ q f‖ ≤ r ∧ payoff L μ q (Function.update f a g) = r := by
  classical
  let c (x : X) := (μ.mass x : ℂ) * q x *
    ∏ j ∈ Finset.univ.erase a, (f j (L j x)).val
  let C (d : D) := ∑ x with L a x = d, c x
  have eqn (g : D → Ball) :
      payoff L μ q (Function.update f a g) = ∑ d, C d * (g d).val := by
    have hp (x : X) : (∏ j, (Function.update f a g j (L j x)).val) =
        (∏ j ∈ Finset.univ.erase a, (f j (L j x)).val) * (g (L a x)).val := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp only [payoff, hp, ← mul_assoc]
    rw [← Finset.sum_fiberwise Finset.univ (L a)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [show C d = _ from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by
      rw [(Finset.mem_filter.mp hx).2]
  choose g hg he using fun d => align (C d)
  refine ⟨g, hg, ∑ d, ‖C d‖, ?_, ?_⟩
  · have h := eqn (f a)
    rw [Function.update_eq_self] at h
    rw [h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro d _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (f a d).property
  rw [eqn, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun d _ => he d

theorem best [Nonempty J] :
    ∃ v : J → D → Circle,
      (∑ x, (μ.mass x : ℂ) * q x * ∏ j, (v j (L j x) : ℂ)) = ↑(value L μ q) := by
  classical
  have aux (s : Finset J) : ∃ f : J → D → Ball, ‖payoff L μ q f‖ = value L μ q ∧
      (∀ j ∈ s, ∀ d, ‖(f j d).val‖ = 1) ∧
      (s.Nonempty → payoff L μ q f = value L μ q) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨f, hf⟩ := attained L μ q
      exact ⟨f, hf, by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨f, hf, hs, _⟩ := ih
      obtain ⟨g, hg, r, hr, he⟩ := respond L μ q f a
      rw [hf] at hr
      have hn := (value_nonneg L μ q).trans hr
      have hu := test_le L μ q (Function.update f a g)
      rw [he, Complex.norm_real, Real.norm_of_nonneg hn] at hu
      obtain rfl := le_antisymm hu hr
      refine ⟨_, by rw [he, Complex.norm_real, Real.norm_of_nonneg hn], ?_, fun _ => he⟩
      intro j hj d
      rcases Finset.mem_insert.mp hj with rfl | h
      · rw [Function.update_self]
        exact hg d
      rw [Function.update_of_ne (show j ≠ a from fun e => ha (e ▸ h))]
      exact hs j h d
  obtain ⟨f, _, hu, he⟩ := aux Finset.univ
  refine ⟨fun j d => unitize (f j d).val, ?_⟩
  have h (j : J) (d : D) := unitize_of_norm (hu j (Finset.mem_univ j) d)
  simpa only [payoff, h] using he Finset.univ_nonempty

end OrderedPhases.Power.Faces
