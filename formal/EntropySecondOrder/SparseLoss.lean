import EntropySecondOrder.Sparse

/-!
# The full perturbation and the loss at each deletion
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

namespace Sparse

variable {n : ℕ} (q : Set.Ioo (0:ℝ) 1)

variable {s : ℝ}

theorem insert_total {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) :
    subTotal (insert i A) = subTotal A + term i := by
  funext a
  simp only [subTotal,sum_insert hi,Pi.add_apply,add_comm]

theorem insert_loss (hs : 0 < s) {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) :
    (law q n).ent s (subTotal (insert i A)) ≤
      (law q n).ent s (subTotal A) + beta s*q := by
  rw [insert_total hi]
  exact (separate q A i hi).entropy_loss hs (term_mean q i) (term_square q i)

theorem deletion (hs : 0 < s) (i : Fin n) :
    (law q n).ent s (subTotal univ) ≤
      (law q n).ent s (subTotal (univ.erase i)) + beta s*q := by
  simpa only [insert_erase (mem_univ i)] using
    insert_loss q hs (notMem_erase i (univ : Finset (Fin n)))

theorem accumulated (hs : 0 < s) (A : Finset (Fin n)) :
    (law q n).ent s (subTotal A) ≤ baseEntropy s + beta s * (A.card*(q:ℝ)) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [show subTotal (∅ : Finset (Fin n)) = 0 by ext; simp [subTotal],
      Noise.zero_ent _ hs]
    simp
  | @insert i A hi ih =>
    apply (insert_loss q hs hi).trans
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith only [ih]

theorem aggregate (n : ℕ) (hs : 0 < s) :
    (law q n).ent s (subTotal univ) ≤ baseEntropy s + beta s * (n*(q:ℝ)) := by
  simpa only [card_univ,Fintype.card_fin] using
    accumulated q hs (univ : Finset (Fin n))

end Sparse
end EntropySecondOrder.Example
