import ReflectedPins.Aligned

/-! The one-sided integer cost model, with its nondecreasing future minimum. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

structure Band (n p : ℕ) (q E : ℝ) where
  P : ℕ → ℝ
  α : ℕ → ℝ
  c : ℕ → ℝ
  start : P 0 = 1
  binary : ∀ i, P i = 0 ∨ P i = 1
  unit : ∀ i, 0 ≤ α i ∧ α i ≤ p
  cost : ∀ i, 0 ≤ c i ∧ c i ≤ p
  integral : ∀ i, ∃ r : ℕ, c i = r
  size : 1 ≤ E
  pos : 0 ≤ q
  floor : ∀ j ≤ n, q*j ≤ (∑ i ∈ range j, α i)+E
  change : (∑ i ∈ range n, |α (i+1)-α i|) ≤ E
  row : ∀ j < n, P j = 1 →
    (∑ i ∈ range (n-j), max (α i-c (j+i)) 0) ≤ 2*E

namespace Band

variable {n p i j : ℕ} {q E : ℝ} (D : Band n p q E)

theorem activity : UnitData D.P := by
  intro i
  rcases D.binary i with h|h <;> rw [h] <;> norm_num

include D in
theorem pay_pos : 0 < E := zero_lt_one.trans_le D.size

def balance (i : ℕ) := seg D.c 0 i-q*i

theorem step (h : i ≤ j) : D.balance j-D.balance i ≤ p*((j:ℝ)-i) := by
  have hs := seg_upper i (j-i) (fun x => (D.cost x).2)
  have hh := seg_add D.c 0 i (j-i)
  rw [zero_add,Nat.add_sub_of_le h] at hh
  rw [Nat.cast_sub h] at hs
  unfold balance
  linarith only [hs,hh,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) D.pos]

def U (i : ℕ) := (Icc (min i n) n).inf' (nonempty_Icc.mpr (min_le_right _ _)) D.balance

theorem choose (i : ℕ) : ∃ j, min i n ≤ j ∧ j ≤ n ∧ D.U i = D.balance j := by
  obtain ⟨j,hj,he⟩ := exists_mem_eq_inf' (s:=Icc (min i n) n)
    (nonempty_Icc.mpr (min_le_right _ _)) D.balance
  exact ⟨j,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,he⟩

theorem mono : Monotone D.U := by
  intro i j hij
  obtain ⟨t,ht,ht',he⟩ := D.choose j
  rw [he]
  exact inf'_le _ (mem_Icc.mpr ⟨(min_le_min hij le_rfl).trans ht,ht'⟩)

theorem lower (hi : i ≤ n) : D.U i ≤ D.balance i :=
  inf'_le _ (mem_Icc.mpr ⟨min_le_left _ _,hi⟩)

theorem finish : D.U n = D.balance n := by
  obtain ⟨j,hj,hj',he⟩ := D.choose n
  rwa [show j=n by omega] at he

theorem active_at (hi : i < n) (hp : D.P i = 1) : D.balance i ≤ D.U i+3*E := by
  obtain ⟨t,ht,ht',he⟩ := D.choose i
  have h : i ≤ t := by omega
  have hs : (∑ j ∈ range (t-i), max (D.α j-D.c (i+j)) 0) ≤ 2*E :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le_sub_right ht' i))
      (fun _ _ _ => le_max_right _ _)).trans (D.row i hi hp)
  have hv := sum_le_sum (s:=range (t-i)) fun j _ => le_max_left (D.α j-D.c (i+j)) 0
  rw [sum_sub_distrib] at hv
  have ht₀ := D.floor (t-i) (by omega)
  rw [Nat.cast_sub h] at ht₀
  have hh := seg_add D.c 0 i (t-i)
  rw [zero_add,Nat.add_sub_of_le h] at hh
  rw [he]
  unfold balance
  unfold seg at hh ⊢
  linarith only [hh,ht₀,hv,hs]

end Band

end Shear

end ReflectedPins
