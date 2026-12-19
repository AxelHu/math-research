import MovingExceptions.Price
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

/-! Tensor products. The dimensions N here are listed in decreasing
order among the retained coordinates, so H j multiplies the first j.
The step estimate needs only that every factor has dimension ≥ 2. -/
namespace MovingExceptions
open Module Submodule

def tensorSize (N : ℕ → ℕ) (q : ℕ) := ∏ i ∈ Finset.range q, N i

def tensorLoss (N : ℕ → ℕ) (r j : ℕ) := tensorSize N r - tensorSize N (r-j)

theorem tensorSize_mono {N : ℕ → ℕ} (hn : ∀ i, 2 ≤ N i) :
    Monotone (tensorSize N) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold tensorSize
  rw [Finset.prod_range_succ]
  exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) (hn j))

theorem tensorLoss_mono {N : ℕ → ℕ} (hn : ∀ i, 2 ≤ N i) (r : ℕ) :
    Monotone (tensorLoss N r) := by
  intro j k h
  exact Nat.sub_le_sub_left (tensorSize_mono hn (Nat.sub_le_sub_left h r)) _

theorem tensorLoss_step {N : ℕ → ℕ} (hn : ∀ i, 2 ≤ N i) (r j : ℕ) :
    tensorLoss N r (j+1) ≤ tensorLoss N r j + tensorLoss N r 1 := by
  rcases j with _|j
  · simp [tensorLoss]
  by_cases h : r ≤ j+1
  · have h₀ : r-(j+1+1) = r-(j+1) := by omega
    unfold tensorLoss
    rw [h₀]
    exact Nat.le_add_right _ _
  have h₁ := tensorSize_mono hn (show r-(j+1) ≤ r-1 by omega)
  have h₂ : tensorSize N (r-1) * 2 ≤ tensorSize N r := by
    have ht := Nat.mul_le_mul_left (tensorSize N (r-1)) (hn (r-1))
    have he : tensorSize N r = tensorSize N (r-1) * N (r-1) := by
      unfold tensorSize
      rw [← Finset.prod_range_succ,show r-1+1=r by omega]
    exact ht.trans_eq he.symm
  unfold tensorLoss
  omega

theorem tensorLoss_factor (N : ℕ → ℕ) (r j : ℕ) :
    tensorLoss N r j =
      ((∏ i ∈ Finset.Ico (r-j) r, N i) - 1) * tensorSize N (r-j) := by
  unfold tensorLoss tensorSize
  rw [Nat.sub_mul,one_mul,mul_comm,Finset.prod_range_mul_prod_Ico _ (Nat.sub_le r j)]

theorem multi_affine_loss (r j : ℕ) :
    tensorLoss (fun _ => 2) r j = 2^r - 2^(r-j) := by
  simp [tensorLoss,tensorSize]

theorem ordered_indices {j : ℕ} (s : Fin j ↪o ℕ) (i : Fin j) : i.val ≤ s i := by
  obtain ⟨n,hn⟩ := i
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hs := s.strictMono (show (⟨n,by omega⟩ : Fin j) < ⟨n+1,hn⟩ by exact Nat.lt_succ_self _)
    exact (ih (by omega)).trans_lt hs

theorem chosen_product_le {N : ℕ → ℕ} (hs : Antitone N)
    {r j : ℕ} (c : Fin j ↪ Fin r) : (∏ i, N (c i).val) ≤ tensorSize N j := by
  let f : Fin j → ℕ := fun i => (c i).val
  have hf : Function.Injective f := Fin.val_injective.comp c.injective
  let s := Finset.univ.image f
  have hc : s.card = j := by simp [s,Finset.card_image_of_injective _ hf]
  let e := s.orderEmbOfFin hc
  have he : Finset.univ.image e = s := by
    ext x
    have hh : Set.range e = (s : Set ℕ) := s.range_orderEmbOfFin hc
    simpa only [Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using
      Set.ext_iff.mp hh x
  change (∏ i, N (f i)) ≤ _
  rw [← Finset.prod_image hf.injOn]
  change (∏ i ∈ s, N i) ≤ _
  calc
    _ = ∏ i, N (e i) := by
      rw [← Finset.prod_image e.injective.injOn,he]
    _ ≤ ∏ i : Fin j, N i.val := Finset.prod_le_prod' (fun i _ => hs (ordered_indices e i))
    _ = _ := Fin.prod_univ_eq_prod_range N j

end MovingExceptions
