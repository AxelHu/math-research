import ProductFibres.TerminalFrame

/-! Refine only an arm still above the scale. Each refinement consumes
one unit from a finite budget and never drops below t times the least
letter contraction. -/
noncomputable section
namespace ProductFibres.Stop
open Function Blocks Finset

variable {I : Type*} [Fintype I] [DecidableEq I]
  {d t R : ℝ} {r : I → ℝ} {n : I → ℕ} {i : I}

theorem advance (ht : 0 < t) (hd : 0 < d) (hR : 0 ≤ R)
    (h₁ : ∀ j, t*d ≤ r j) (h₂ : ∀ j, r j * R^(n j) ≤ t)
    (hi : t < r i) {c : ℝ} (hc : d ≤ c) (hc' : c ≤ R) :
    let r' := update r i (r i*c)
    let n' := update n i (n i-1)
    (∑ j, n' j) < ∑ j, n j ∧
      (∀ j, t*d ≤ r' j) ∧ (∀ j, r' j * R^(n' j) ≤ t) := by
  have hn : n i ≠ 0 := by
    intro h
    have : r i ≤ t := by simpa [h] using h₂ i
    exact hi.not_ge this
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [sum_update_of_mem (mem_univ i),← add_sum_erase _ n (mem_univ i),
      ← erase_eq]
    omega
  · intro j
    by_cases he : j = i
    · subst j
      rw [update_self]
      exact mul_le_mul hi.le hc hd.le (ht.trans hi).le
    · rw [update_of_ne he]
      exact h₁ j
  · intro j
    by_cases he : j = i
    · subst j
      rw [update_self,update_self]
      calc
        _ ≤ r i * R * R^(n i - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (ht.trans hi).le)
            (pow_nonneg hR _)
        _ = r i * R^n i := by
          rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n i)]
        _ ≤ t := h₂ i
    · rw [update_of_ne he,update_of_ne he]
      exact h₂ j

variable {X : I → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]

theorem refine_scales {g : Frame (∀ i, X i)} (hr : scales g r)
    (A : X i ≃L[ℝ] X i) {c : ℝ} (ha : ∀ x, ‖A x‖ = c * ‖x‖) :
    scales (g * arm i A) (update r i (r i*c)) := by
  intro x j
  rw [Units.val_mul,ContinuousLinearMap.mul_apply,hr]
  by_cases he : j = i
  · subst j
    rw [arm_self,ha,update_self,mul_assoc]
  · rw [arm_other i A x he,update_of_ne he]

theorem affine_step (g : Frame (∀ i, X i)) (z : ∀ i, X i)
    (A : X i ≃L[ℝ] X i) (b : X i) :
    (fun x => z + g.val x) ∘ Arm.act i (fun x => b + A x) =
      fun x => (z + g.val (Pi.single i b)) + (g * arm i A).val x := by
  ext x
  rw [Function.comp_apply,affine,map_add,add_assoc,Units.val_mul,ContinuousLinearMap.mul_apply]

end ProductFibres.Stop
