import EntropySecondOrder.EntropyLoss
import EntropyIncrements.GaussData

/-!
# The three-point law and its independent product

One point has mass 1−q, the two nonzero points have mass q/2 each.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

namespace Sparse

variable {n : ℕ} (q : Set.Ioo (0:ℝ) 1)

def digit (d : Fin 3) : ℤ := if d = 0 then 0 else if d = 1 then 1 else -1
def freq (d : Fin 3) : ℝ := if d = 0 then 1-q else q/2

theorem freq_pos (d : Fin 3) : 0 < freq q d := by
  unfold freq
  split
  · exact sub_pos.mpr q.2.2
  exact half_pos q.2.1

theorem freq_total : ∑ d, freq q d = 1 := by
  norm_num [Fin.sum_univ_succ,freq]
  ring

abbrev Labels (n : ℕ) := Fin n → Fin 3

def law (n : ℕ) : Noise (Labels n) :=
  ⟨Gauss.weight (fun _ => freq q), weight_pos (fun _ => freq_pos q),
    weight_sum (fun _ => freq_total q)⟩

def term (i : Fin n) (a : Labels n) := digit (a i)

def subTotal (A : Finset (Fin n)) (a : Labels n) := ∑ i ∈ A, term i a

theorem marginal (i : Fin n) (f : Fin 3 → ℝ) :
    (∑ a, (law q n).p a * f (a i)) = ∑ d, freq q d * f d := by
  let p := fun (j : Fin n) (d : Fin 3) => freq q d * (if j = i then f d else 1)
  calc
    _ = ∑ a : Labels n, ∏ j, p j (a j) := by
      refine sum_congr rfl fun a _ => ?_
      simp only [p,prod_mul_distrib]
      have h : (∏ j, if j = i then f (a j) else (1:ℝ)) = f (a i) := by
        rw [prod_eq_single i]
        · simp
        · exact fun j _ hj => if_neg hj
        · simp
      rw [h]
      rfl
    _ = ∏ j, ∑ d, p j d := (Fintype.prod_sum p).symm
    _ = _ := by
      rw [prod_eq_single i]
      · simp [p]
      · intro j _ hj
        simp [p,hj,freq_total]
      · simp

theorem term_mean (i : Fin n) :
    (∑ a, (law q n).p a * (term i a:ℝ)) = 0 := by
  apply (marginal q i (fun d => (digit d:ℝ))).trans
  norm_num [Fin.sum_univ_succ,freq,digit,show (2 : Fin 3) ≠ 1 by decide]

theorem term_square (i : Fin n) :
    (∑ a, (law q n).p a * (term i a:ℝ)^2) = q := by
  apply (marginal q i (fun d => (digit d:ℝ)^2)).trans
  norm_num [Fin.sum_univ_succ,freq,digit,show (2 : Fin 3) ≠ 1 by decide]
  ring

theorem separate (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A) :
    (law q n).Separate (subTotal A) (term i) := by
  intro f
  let p := fun _ : Fin n => freq q
  refine (weight_piecewise (w := p) (fun _ => freq_total q) A
    (fun a => f (subTotal A a) (term i a))).symm.trans ?_
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have h : subTotal A (A.piecewise a b) = subTotal A a := by
    refine sum_congr rfl fun j hj => ?_
    rw [term,term,piecewise_eq_of_mem _ _ _ hj]
  rw [h,term,piecewise_eq_of_notMem _ _ _ hi,mul_assoc]
  rfl

end Sparse
end EntropySecondOrder.Example
