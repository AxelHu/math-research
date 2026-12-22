import EntropySlopes.Gaussian.Row

/-!
# Label entropy under a probability weight

A weighted logarithmic comparison with any positive envelope only needs
its total mass on the attained labels.
-/

open Real Finset Filter EntropyIncrements
open scoped Topology
noncomputable section

namespace EntropySlopes.Gaussian

namespace Lattice

variable {Ω Γ : Type*} [Fintype Ω] [DecidableEq Γ]

def mass (w : Ω → ℝ) (K : Ω → Γ) (y : Γ) :=
  ∑ i with K i = y, w i

def cost (w : Ω → ℝ) (K : Ω → Γ) :=
  ∑ i, w i * (-log (mass w K (K i)))

variable {w : Ω → ℝ} (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)

theorem mass_pos (hw : ∀ i, 0 < w i) (K : Ω → Γ) (i : Ω) : 0 < mass w K (K i) :=
  sum_pos (fun j _ => hw j) ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

include hw in
theorem cancel_mass (K : Ω → Γ) (C : Γ → ℝ) :
    (∑ i, w i * (C (K i) / mass w K (K i))) = ∑ y ∈ univ.image K, C y := by
  rw [← sum_fiberwise_of_maps_to (g := K)
    (t := univ.image K) (fun i hi => mem_image_of_mem K hi)]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have h := mass_pos hw K j
  calc
    _ = ∑ i with K i = K j, w i * (C (K j) / mass w K (K j)) :=
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := by
      rw [← sum_mul]
      change mass w K (K j) * _ = _
      field_simp

include hw hs in
theorem cost_le (K : Ω → Γ) (C : Γ → ℝ) (hc : ∀ i, 0 < C (K i)) :
    cost w K ≤ (∑ i, w i * (-log (C (K i)))) + (∑ y ∈ univ.image K, C y) - 1 := by
  rw [← cancel_mass hw K C,← hs,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have ha := mass_pos hw K i
  have h := Real.log_le_sub_one_of_pos (div_pos (hc i) ha)
  rw [Real.log_div (hc i).ne' ha.ne'] at h
  nlinarith only [mul_le_mul_of_nonneg_left h (hw i).le]

include hw hs in
theorem cost_card (K : Ω → Γ) : cost w K ≤ log (univ.image K).card := by
  have he : (univ.image K).Nonempty := by
    by_contra! h
    rw [image_eq_empty] at h
    rw [h,sum_empty] at hs
    norm_num at hs
  have hm : 0 < ((univ.image K).card : ℝ) := by exact_mod_cast card_pos.mpr he
  have h := cost_le hw hs K (fun _ => ((univ.image K).card : ℝ)⁻¹) (fun _ => by positivity)
  rw [← sum_mul,hs,one_mul,log_inv,neg_neg,sum_const,nsmul_eq_mul,mul_inv_cancel₀ hm.ne',
    add_sub_cancel_right] at h
  exact h

def envelope (w : Ω → ℝ) (K : Ω → ℤ) (y : ℤ) :=
  ∑ i, w i * kernel (K i) y

include hw in
theorem envelope_pos (K : Ω → ℤ) (i : Ω) : 0 < envelope w K (K i) :=
  sum_pos (fun j _ => mul_pos (hw j) (kernel_pos _ _)) ⟨i,mem_univ _⟩

include hw hs in
theorem envelope_total (K : Ω → ℤ) (s : Finset ℤ) : ∑ y ∈ s, envelope w K y ≤ 4 := by
  unfold envelope
  rw [sum_comm]
  calc
    _ ≤ ∑ i, w i * 4 := by
      apply sum_le_sum
      intro i _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (row s (K i)) (hw i).le
    _ = _ := by rw [← sum_mul,hs,one_mul]

end Lattice
end EntropySlopes.Gaussian
