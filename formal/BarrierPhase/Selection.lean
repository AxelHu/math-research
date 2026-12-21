import BarrierPhase.Success

/-! Selecting exactly one subtree. The bounds hold for every realization
of the family and do not require independent displacements. -/

namespace BarrierPhase

open Finset Real

noncomputable section

variable {ι : Type*} [DecidableEq ι] {p q : ι → ℝ}

def selected (s : Finset ι) (a b : ι → ℝ) : ℝ :=
  ∑ i ∈ s, a i * ∏ j ∈ s.erase i, b j

theorem selected_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (a b : ι → ℝ) :
    selected (insert i s) a b = a i * ∏ j ∈ s, b j + b i * selected s a b := by
  unfold selected
  rw [sum_insert hi, erase_insert hi, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hne : i ≠ j := fun e ↦ hi (e.symm ▸ hj)
  rw [erase_insert_of_ne hne, prod_insert (fun h ↦ hi (mem_erase.mp h).2)]
  ring

theorem selected_interval (hp : Valid p) (hq : Valid q) (hle : ∀ i, q i ≤ p i)
    (s : Finset ι) :
    selected s (fun i ↦ p i - q i) (fun j ↦ 1 - p j) ≤
        (∏ j ∈ s, (1 - q j)) - ∏ j ∈ s, (1 - p j) ∧
      (∏ j ∈ s, (1 - q j)) - ∏ j ∈ s, (1 - p j) ≤
        selected s (fun i ↦ p i - q i) (fun j ↦ 1 - q j) := by
  induction s using Finset.induction_on with
  | empty => simp [selected]
  | @insert i s hi ih =>
    rw [selected_insert hi, selected_insert hi, prod_insert hi, prod_insert hi]
    have h := prod_le_prod (s := s) (fun j _ ↦ sub_nonneg.mpr (hp j).2)
        (fun j _ ↦ sub_le_sub_left (hle j) (1 : ℝ))
    have h' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hle i))
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr (hp i).2), h']
    · linarith only [mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr (hq i).2), h']

theorem Valid.interval [Fintype ι] (hp : Valid p) (hq : Valid q) (hle : ∀ i, q i ≤ p i) :
    selected univ (fun i ↦ p i - q i) (fun j ↦ 1 - p j) ≤ success p - success q ∧
    success p - success q ≤ selected univ (fun i ↦ p i - q i) (fun j ↦ 1 - q j) := by
  unfold success
  rw [sub_sub_sub_cancel_left]
  exact selected_interval hp hq hle _

private theorem two_roots {a b : ℝ} (hb : 0 ≤ b)
    (ha' : a ≤ 1) (hb' : b ≤ 1) :
    (1 - a^2) * b + a * (1 - b^2) ≤ 1 - a^2 * b^2 := by
  have hab : a * b ≤ 1 := mul_le_one₀ ha' hb hb'
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'))
    (sub_nonneg.mpr hab)]

theorem selected_sqrt (hp : Valid p) (s : Finset ι) :
    selected s p (fun j ↦ √(1 - p j)) ≤ 1 - ∏ j ∈ s, (1 - p j) := by
  induction s using Finset.induction_on with
  | empty => simp [selected]
  | @insert i s hi ih =>
    have h₀ : ∀ j ∈ s, 0 ≤ 1 - p j := fun j _ ↦ sub_nonneg.mpr (hp j).2
    have hs := prod_le_one h₀ (fun j _ ↦ sub_le_self _ (hp j).1)
    have hi₀ := sub_nonneg.mpr (hp i).2
    have ht := two_roots
      (sqrt_nonneg (∏ j ∈ s, (1 - p j)))
      (sqrt_le_one.mpr (sub_le_self _ (hp i).1)) (sqrt_le_one.mpr hs)
    rw [sq_sqrt hi₀, sq_sqrt (prod_nonneg h₀), sub_sub_cancel, sqrt_prod s h₀] at ht
    rw [selected_insert hi, prod_insert hi]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (sqrt_nonneg _))).trans ht

theorem Valid.sqrt_cost [Fintype ι] (hp : Valid p) :
    (∑ i, p i * √(∏ j ∈ univ.erase i, (1 - p j))) ≤ success p := by
  refine le_trans ?_ (selected_sqrt hp univ)
  refine sum_le_sum fun i _ ↦ ?_
  rw [sqrt_prod _ (fun j _ ↦ sub_nonneg.mpr (hp j).2)]

end

end BarrierPhase
