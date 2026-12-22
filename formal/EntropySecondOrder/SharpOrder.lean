import EntropySecondOrder.Deletions

/-!
# The deletion lower bound in the same notation as the upper bound

Choose the scale before the order. All hypotheses on the input laws
and all packing constraints are conclusions of this theorem.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

open Sparse

theorem deletion_example (A : ℝ) :
    ∃ s : ℝ, 0 < s ∧ ∀ (n : ℕ) (hn : 0 < n),
      let w := masses (n := n) (rate hn) s
      let X := inputs (n := n)
      let lam := fun _ : Index n => 1/(n:ℝ)
      let B := fun i : Index n => univ.erase i
      (∀ i a, 0 < w i a) ∧ (∀ i, HasSum (w i) 1) ∧
      (∀ i, Summable (fun a => w i a * (-log (w i a)))) ∧
      (∀ i, (B i).Nonempty) ∧ (∀ j, 0 < lam j) ∧
      (∀ i, (∑ j, if i ∈ B j then lam j else 0) = 1) ∧
      (∑ j, lam j) = 1 + 1/(n:ℝ) ∧
      A < subsetEntropy w X univ ∧
      exp (2*subsetEntropy w X univ) + ((∑ j, lam j)-1) <
        ∑ j, lam j * exp (2*subsetEntropy w X (B j)) := by
  obtain ⟨s,hs,h⟩ := sharp_order A
  refine ⟨s,hs,fun n hn => ?_⟩
  obtain ⟨hp,ht,hf,hb,hc,hw⟩ := admissible hn hs
  obtain ⟨ha,hd⟩ := h n hn
  refine ⟨hp,ht,hf,hb,fun _ => by dsimp; positivity,hc,hw,ha,?_⟩
  have hx := (div_lt_iff₀' (by positivity : (0:ℝ) < n)).mpr hd
  unfold deficit at hx
  rw [hw,add_sub_cancel_left]
  exact (lt_sub_iff_add_lt'.mp hx)

end EntropySecondOrder.Example
