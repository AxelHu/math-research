import EntropyIncrements.ProductPower
import EntropyIncrements.Orders
import EntropyIncrements.Countable.IID

/-!
# Strict increase at all convolution orders

There are n other deletions containing any given input. The proof uses
the same alphabet and mass function at every order.
-/

noncomputable section
open Finset Real
namespace EntropyIncrements.Gauss

theorem deletion_packing {n : ℕ} (hn : 0 < n) (i : Fin (n+1)) :
    (∑ j : Fin (n+1), if i ∈ univ.erase j then 1 / (n : ℝ) else 0) ≤ 1 := by
  have hf : univ.filter (fun j => i ∈ univ.erase j) = univ.erase i := by
    ext j
    simp only [mem_filter, mem_univ, mem_erase, true_and, and_true, ne_comm]
  rw [← sum_filter, hf, sum_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

variable {Ω G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (w : Ω → ℝ) (X : Ω → G) (hw : ∀ i, 0 < w i)
    (hs : HasSum w 1) (he : Summable (fun x => w x * (-log (w x))))
    (hp : 0 < countableEntropy w X)
include hw hs he hp

theorem iid_increment {n : ℕ} (hn : 0 < n) :
    let h := log (1+1/(n:ℝ))/2
    h*(1-exp (-iidEntropy w X n)) ≤ increment (iidEntropy w X n) h ∧
    increment (iidEntropy w X n) h < iidEntropy w X (n+1) - iidEntropy w X n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨D, _, hd⟩ := countable_product_data
    (w := fun _ : Fin (n+1) => w) (fun _ => hw) (fun _ => hs) (fun _ => he)
    (fun _ => X) (fun j => univ.erase j) (fun _ => 1/(n:ℝ))
    (fun _ => by positivity) (deletion_packing hn)
  exact D.deletions hn (Fintype.card_fin _) (fun _ => rfl)
    (iidEntropy_pos_of_pos w X hw hs he hn hp)
    (countableEntropy_erase_eq_iidEntropy w X hs) (fun j => (hd j).differentiable_one)

theorem iid_power_step {n : ℕ} (hn : 0 < n) :
    (exp (iidEntropy w X n) - 1) / √(n : ℝ) <
      (exp (iidEntropy w X (n+1)) - 1) / √((n+1 : ℕ) : ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm := iidEntropy_pos_of_pos w X hw hs he hn hp
  have h := (iid_increment w X hw hs he hp hn).2
  rw [lt_sub_iff_add_lt, increment_eq _ _ hm.le, log_lt_iff_lt_exp
    (by have := sub_pos.mpr (one_lt_exp_iff.mpr hm); positivity),
    exp_half, exp_log (by positivity)] at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have heq : √((n+1 : ℕ) : ℝ) = √(1+1/(n:ℝ)) * √(n:ℝ) := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  rw [heq, ← mul_assoc, mul_comm _ (√(1+1/(n:ℝ)))]
  exact mul_lt_mul_of_pos_right (by linarith only [h]) (by positivity)

theorem iid_power_strictMono :
    StrictMonoOn (fun n => (exp (iidEntropy w X n) - 1) / √(n : ℝ)) (Set.Ici 1) := by
  intro a ha b _ hab
  have h : ∀ m, a < m →
      (exp (iidEntropy w X a) - 1) / √(a:ℝ) <
        (exp (iidEntropy w X m) - 1) / √(m:ℝ) := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => exact iid_power_step w X hw hs he hp ha
    | succ n hn ih => exact ih.trans (iid_power_step w X hw hs he hp (by omega))
  exact h b hab

end EntropyIncrements.Gauss
