import AtomicProfiles.Allocate

/-! A profile lower bound with a finite horizon, including all
discontinuities in the rank budget. -/

noncomputable section
namespace AtomicProfiles
open Finset

def wordCost (C : ℝ) (m i : ℕ) := C * load m i / (m*2^i : ℕ)

def profile (m N : ℕ) (z : ℕ → ℝ) :=
  ∑ i ∈ range N, allowance m i * z i

variable {m : ℕ} {C : ℝ} {z : ℕ → ℝ}

theorem finite_masses (hm : 2 ≤ m) (hC : 0 < C) (hz : ∀ i, 0 ≤ z i)
    (ha : Antitone z) (N : ℕ) :
    ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i) ∧ Summable p ∧ (∀ i, N ≤ i → p i = 0) ∧
      ∑' i, p i ≤ 1 ∧ min 1 (profile m N z / (2*C)) ≤ ∑' i, p i ∧
      ∀ i, p i * wordCost C m i ≤ truncateErrors z N i - truncateErrors z N (i+1) := by
  let t := truncateErrors z N
  let a := fun i => allowance m i * (t i - t (i+1)) / C
  have ht : ∀ i, 0 ≤ t i := fun i => by
    unfold t truncateErrors
    split
    · exact hz i
    · exact le_rfl
  have hd (i) : 0 ≤ t i - t (i+1) := sub_nonneg.mpr
    (truncate_mono hz ha N (Nat.le_succ _))
  have hn (i) : 0 ≤ a i :=
    div_nonneg (mul_nonneg (allowance_nonneg _ _) (hd i)) hC.le
  obtain ⟨p,hp,hps,hf,hle,he⟩ := clipped_allocation N a hn
  refine ⟨p, hp, hps, hf, he.trans_le (min_le_left _ _), ?_, ?_⟩
  · rw [he]
    apply min_le_min le_rfl
    have ht' : t N = 0 := if_neg (lt_irrefl _)
    have hsum := weighted_drop (allowance_nonneg m) (allowance_double m) ht N ht'
    have heq : profile m N z = ∑ i ∈ range N, allowance m i * t i := by
      apply sum_congr rfl
      intro i hi
      rw [show t i = z i from if_pos (mem_range.mp hi)]
    rw [heq]
    unfold a
    rw [← divided_sum, ← div_div]
    exact div_le_div_of_nonneg_right (by linarith only [hsum]) hC.le
  · intro i
    have hm' : 0 < m := by omega
    have hn' : 0 < ((m*2^i:ℕ):ℝ) := by positivity
    have hcost : 0 ≤ wordCost C m i := by unfold wordCost; positivity
    apply (mul_le_mul_of_nonneg_right (hle i) hcost).trans
    calc
      _ = rate m i * load m i * (t i - t (i+1)) := by
        unfold a allowance wordCost
        field_simp
      _ ≤ _ := by
        have hr := (load_bounds hm i).2.2.2
        exact (mul_le_mul_of_nonneg_right hr (hd i)).trans_eq (one_mul _)

end AtomicProfiles
