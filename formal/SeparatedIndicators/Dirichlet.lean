import SeparatedIndicators.Energy

/-!
A discrete obstacle problem for the next-order correction.
The variational inequality includes the exact distance term.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle
open Finset

def laplace (r : ℕ → ℝ) (i : ℕ) := 2*r i-r (i-1)-r (i+1)

def action (n : ℕ) (δ h : ℝ) (r : ℕ → ℝ) :=
  ∑ i ∈ range n, ((r (i+1)-r i)^2+2*δ*(h-r (i+1)))

theorem dirichlet {n : ℕ} {r : ℕ → ℝ} (h0 : r 0 = 0) (hn : r n = 0) :
    ∑ i ∈ range n, (r (i+1)-r i)^2 =
      ∑ i ∈ range n, r (i+1)*laplace r (i+1) := by
  have ha := by_parts (fun i => r (i+1)-r i) 1 h0 hn
  simp only [one_mul,← sq] at ha
  rw [ha]
  apply sum_congr rfl
  intro i _
  rw [laplace,Nat.add_sub_cancel]
  ring

theorem action_minimum {n : ℕ} {δ h : ℝ} {r v : ℕ → ℝ}
    (hr0 : r 0 = 0) (hrn : r n = 0) (hv0 : v 0 = 0) (hvn : v n = 0)
    (hv : ∀ i ≤ n, v i ≤ h)
    (hm : ∀ i, 0 < i → i < n →
      laplace r i = δ ∨ (r i = h ∧ laplace r i ≤ δ)) :
    action n δ h r + ∑ i ∈ range n, ((v (i+1)-r (i+1))-(v i-r i))^2
      ≤ action n δ h v := by
  let d := fun i => v i-r i
  have hz : d 0 = 0 := by simp [d,hv0,hr0]
  have hn : d n = 0 := by simp [d,hvn,hrn]
  have he : (∑ i ∈ range n, (r (i+1)-r i)*(d (i+1)-d i)) =
      ∑ i ∈ range n, d (i+1)*laplace r (i+1) := by
    have ha := by_parts (fun i => r (i+1)-r i) 1 hz hn
    simp only [one_mul] at ha
    rw [ha]
    apply sum_congr rfl
    intro i _
    rw [laplace,Nat.add_sub_cancel]
    ring
  have hc : 0 ≤ ∑ i ∈ range n, d (i+1)*(laplace r (i+1)-δ) := by
    apply sum_nonneg
    intro i hi
    have hi' := mem_range.mp hi
    by_cases hf : i+1 = n
    · rw [hf,hn,zero_mul]
    rcases hm (i+1) (by omega) (by omega) with ha | ⟨ha,hb⟩
    · rw [ha,sub_self,mul_zero]
    · apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr hb)
      exact sub_nonpos.mpr (ha.symm ▸ hv (i+1) (by omega))
  simp only [mul_sub (d _),sum_sub_distrib] at hc
  rw [← he] at hc
  have hid : action n δ h v = action n δ h r +
      (∑ i ∈ range n, (d (i+1)-d i)^2) +
      2*((∑ i ∈ range n, (r (i+1)-r i)*(d (i+1)-d i)) -
         ∑ i ∈ range n, d (i+1)*δ) := by
    unfold action
    rw [← sum_add_distrib,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by unfold d; ring)
  rw [hid]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hc)

end SeparatedIndicators.Obstacle
