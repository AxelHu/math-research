import EntropySecondOrder.FractionalPower
import EntropyIncrements.IIDPower

/-!
# Powers at consecutive orders of convolution

The inputs may be deterministic. Strictness here comes from the
gap between the splice point 63 and the constant 64.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

variable {Ω G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (w : Ω → ℝ) (X : Ω → G) (hw : ∀ i, 0 < w i)
    (hs : HasSum w 1) (he : Summable (fun x => w x * (-log (w x))))

omit [IsAddTorsionFree G] in
theorem iid_one : iidEntropy w X 1 = countableEntropy w X := by
  classical
  let e := Equiv.funUnique (Fin 1) Ω
  have hm (a : Fin 1 → Ω) :
      countableAtom (Gauss.weight (fun _ : Fin 1 => w))
          (fun b => ∑ i, X (b i)) a = countableAtom w X (e a) := by
    unfold countableAtom
    rw [← e.tsum_eq]
    exact tsum_congr fun b => by simp [Gauss.weight,e,Equiv.funUnique_apply]
  unfold iidEntropy countableEntropy
  rw [← e.tsum_eq]
  refine tsum_congr fun a => ?_
  rw [hm]
  simp [Gauss.weight,e,Equiv.funUnique_apply]

include hw hs he

theorem deletion_step {n : ℕ} (hn : 0 < n) :
    iidEntropy w X n ≤ iidEntropy w X (n+1) ∧
    (1+1/(n:ℝ))*exp (2*iidEntropy w X n) <
      exp (2*iidEntropy w X (n+1)) + 64/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let A := fun j : Fin (n+1) => univ.erase j
  let p := fun _ : Fin (n+1) => 1/(n:ℝ)
  let v := fun _ : Fin (n+1) => w
  let Y := fun _ : Fin (n+1) => X
  have hp (j) : 0 ≤ p j := by unfold p; positivity
  have ht : ∑ j, p j = 1+1/(n:ℝ) := by
    rw [show (∑ j, p j) = ∑ _ : Fin (n+1), 1/(n:ℝ) from rfl,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
  have hz (j) : subsetEntropy v Y (A j) = iidEntropy w X n :=
    countableEntropy_erase_eq_iidEntropy w X hs j
  have hfull : subsetEntropy v Y univ = iidEntropy w X (n+1) := rfl
  obtain ⟨D,_⟩ := countable_product_data (w := v) (fun _ => hw) (fun _ => hs)
    (fun _ => he) Y A p hp (deletion_packing hn)
  constructor
  · exact (hz 0).symm.le.trans ((D.part_le 0).trans hfull.le)
  · have hs' : 1 < ∑ j, p j := ht.symm ▸ lt_add_of_pos_right _ (by positivity)
    have hb := plain_strict D (fractional_splice Y (fun _ => hw) (fun _ => hs)
      (fun _ => he) A p hp (deletion_packing hn) le_rfl) hs'
    simp_rw [hz,hfull] at hb
    rw [← sum_mul,ht,add_sub_cancel_left,mul_one_div] at hb
    exact hb

theorem input_lower {n : ℕ} (hn : 0 < n) :
    countableEntropy w X ≤ iidEntropy w X n := by
  induction n, hn using Nat.le_induction with
  | base => exact (iid_one w X).ge
  | succ n hn ih => exact ih.trans (deletion_step w X hw hs he hn).1

end EntropySecondOrder
