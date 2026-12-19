import PeakFlat.LabeledPhaseTransfer
import PeakFlat.Block

/-! Transfer perturbation when replacing all phases by the retained
phase of the block's own peak. Other peaks contribute additively to
the uniform error bound before any estimate of their tails. -/
noncomputable section
namespace PeakFlat.MultipeakTransferBound
open Finset PeakFlat.LabeledPhaseTransfer
variable {S E : Type*} [Fintype S] [Fintype E]

theorem product_phase_norm_le_one (J : Finset ℤ) (a : ℤ→ℂ) (ha : ∀ j,‖a j‖≤1) :
    ‖∏ j∈J,a j‖≤1 := by
  rw [norm_prod]
  exact prod_le_one (fun _ _=>norm_nonneg _) (fun j _=>ha j)

theorem many_phase_vs_one (J : Finset ℤ) (j₀ : ℤ) (hj₀ : j₀∈J) (a : ℤ→ℂ)
    (ha : ∀ j,‖a j‖≤1) (h : ℤ→ℝ) (ha₀ : ∀ j,‖a j-1‖≤h j) (v : ℂ) (ε : ℝ)
    (hv : ‖a j₀-v‖≤ε) :
    ‖(∏ j∈J,a j)-v‖≤ε+∑ j∈J.erase j₀,h j := by
  classical
  have H := PeakFlat.phases (J.erase j₀) a (fun _=>1) ha (fun _=>by simp)
  simp only [prod_const_one] at H
  have H' := H.trans (sum_le_sum (fun i _=>ha₀ i))
  have he : (∏ j∈J,a j)-v =
      ((∏ j∈J.erase j₀,a j)-1)*a j₀+(a j₀-v) := by
    rw [←prod_erase_mul _ _ hj₀]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact ((add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (ha j₀)).trans H') hv).trans_eq
    (add_comm _ _))

theorem multipeak_block_operator_trim (p : S→E→ℝ) (next : S→E→S)
    (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1)
    (a : ℕ→ℤ→S→E→ℂ) (b : ℕ→S→E→ℂ) (hₐ : ∀ n j s e,‖a n j s e‖≤1)
    (hᵦ : ∀ n s e,‖b n s e‖≤1) (J : Finset ℤ) (j₀ : ℤ) (hj₀ : j₀∈J)
    (h : ℕ→ℤ→ℝ) (ε : ℕ→ℝ) (hE : ∀ n s e,‖a n j₀ s e-b n s e‖≤ε n)
    (hA : ∀ n j s e,‖a n j s e-1‖≤h n j) (hε : ∀ n,0≤ε n) (hH : ∀ n j,0≤h n j)
    (t len : ℕ) :
    ‖products (fun n=>step p next (fun s e=>∏ j∈J,a n j s e) hp hm zero_le_one
      (fun s e=>product_phase_norm_le_one J _ (fun j=>hₐ n j s e))) t len -
      products (fun n=>step p next (b n) hp hm zero_le_one (hᵦ n)) t len‖ ≤
      ∑ n∈range len,(ε (t+n)+∑ j∈J.erase j₀,h (t+n) j) := by
  classical
  let A n := step p next (fun s e=>∏ j∈J,a n j s e) hp hm zero_le_one
    (fun s e=>product_phase_norm_le_one J _ (fun j=>hₐ n j s e))
  let B n := step p next (b n) hp hm zero_le_one (hᵦ n)
  change ‖products A t len-products B t len‖ ≤ _
  refine products_difference A B (fun _=>step_norm _ _ _ _ _ _ _) (fun _=>step_norm _ _ _ _ _ _ _)
    (fun n=>ε n+∑ j∈J.erase j₀,h n j) ?_ t len
  intro n
  exact step_sub_bound _ _ _ _ hp hm zero_le_one
    (fun s e=>product_phase_norm_le_one J _ (fun j=>hₐ n j s e)) zero_le_one (hᵦ n)
    (add_nonneg (hε n) (sum_nonneg (fun j _=>hH n j)))
    (fun s e=>many_phase_vs_one J j₀ hj₀ (fun j=>a n j s e) (fun j=>hₐ n j s e)
      (h n) (fun j=>hA n j s e) (b n s e) (ε n) (hE n s e))

#print axioms multipeak_block_operator_trim
end PeakFlat.MultipeakTransferBound
