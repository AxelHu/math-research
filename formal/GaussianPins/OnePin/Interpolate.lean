import GaussianPins.OnePin.Width

/-! Keep a fixed alphabet. Replace the initial square digits by the
prescribed rotated rectangle digits one at a time. -/
noncomputable section
namespace OnePin
open GaussianPins GaussianPins.Thin ExactPins Metric

structure Family where
  p : Plan
  room : p.size ≤ capacity p.r

namespace Family
variable (f : Family)

abbrev L := count f.p.m H

def index (j : ℕ) (i : Fin f.p.size) : Fin (f.L+f.p.size) :=
  if hi : i.val<f.L ∧ i.val<j then Fin.castAdd f.p.size ⟨i.val,hi.1⟩
  else Fin.natAdd f.L i

lemma index_inj (j : ℕ) : Function.Injective (f.index j) := by
  intro i k he
  have hv := congrArg Fin.val he
  unfold index at hv
  split_ifs at hv <;> simp only [Fin.val_castAdd,Fin.val_natAdd] at hv <;>
    apply Fin.ext <;> omega

lemma index_step (j : ℕ) (i : Fin f.p.size) (hi : i.val≠j) :
    f.index (j+1) i=f.index j i := by
  unfold index
  split_ifs <;> first | rfl | omega

def atDigit (j : ℕ) (i : Fin f.p.size) :=
  (denom:ℂ)*layout true f.p.m f.p.r f.room (f.index j i)

lemma center_digit {j : ℕ} {i : Fin f.p.size} (hi : ¬(i.val<f.L ∧ i.val<j)) :
    f.atDigit j i=(denom:ℂ)*core f.p.r f.room i := by
  simp only [atDigit,index,dif_neg hi,layout,Fin.append_right]

lemma bank_digit {j : ℕ} {i : Fin f.p.size} (hi : i.val<f.L ∧ i.val<j) :
    f.atDigit j i=f.p.digit true (Fin.castAdd f.p.n ⟨i.val,hi.1⟩) := by
  simp only [atDigit,index,dif_pos hi,layout,Fin.append_left,
    Plan.digit,Thin.factor,ite_true]

lemma lattice_digit (j : ℕ) (i : Fin f.p.size) : lattice (f.atDigit j i) := by
  by_cases hi : i.val<f.L ∧ i.val<j
  · rw [f.bank_digit hi]
    exact f.p.digit_lattice _ _
  rw [f.center_digit hi]
  have hf : lattice (denom:ℂ) := ⟨250000000001,0,by simp [denom],by simp⟩
  exact hf.mul (grid_lattice _ _)

lemma center_norm {j : ℕ} {i : Fin f.p.size} (hi : ¬(i.val<f.L ∧ i.val<j)) :
    ‖f.atDigit j i‖≤2*(f.p.m:ℝ) := by
  rw [f.center_digit hi,norm_mul,Complex.norm_real,Real.norm_of_nonneg denom_pos.le]
  have he : denom*(f.p.r:ℝ)≤f.p.m := by unfold denom; exact_mod_cast f.p.small
  exact (mul_le_mul_of_nonneg_left (core_bd f.room i) denom_pos.le).trans (by linarith)

lemma norm_bound (j : ℕ) (i : Fin f.p.size) :
    ‖f.atDigit j i‖≤denom*(6*(f.p.m:ℝ)) := by
  rw [atDigit,norm_mul,Complex.norm_real,Real.norm_of_nonneg denom_pos.le]
  exact mul_le_mul_of_nonneg_left (layout_bd true f.room f.p.room _) denom_pos.le

lemma gap (j : ℕ) {i k : Fin f.p.size} (h : i≠k) :
    denom≤dist (f.atDigit j i) (f.atDigit j k) := by
  rw [atDigit,atDigit,Complex.dist_eq,←mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg denom_pos.le]
  exact le_mul_of_one_le_right denom_pos.le (layout_gap true f.room f.p.room
    f.p.narrow ((f.index_inj j).ne h))

lemma L_le : f.L≤f.p.size := Nat.le_add_right _ _

lemma exchange {j : ℕ} (hj : j<f.L) :
    ∃ i : Fin f.p.size, f.atDigit j i ≠ f.atDigit (j+1) i ∧
      ∀ k, k≠i → f.atDigit j k=f.atDigit (j+1) k := by
  let i : Fin f.p.size := ⟨j,hj.trans_le f.L_le⟩
  refine ⟨i,?_,fun k hk => ?_⟩
  · have hn : f.index j i≠f.index (j+1) i := by
      intro h
      have he := congrArg Fin.val h
      simp only [index,i,lt_self_iff_false,and_false,dif_neg,not_false_eq_true,hj,
        Nat.lt_succ_self,and_self,dif_pos,Fin.val_natAdd,Fin.val_castAdd] at he
      omega
    have hgap := layout_gap true f.room f.p.room f.p.narrow hn
    have hpos : 0<dist (f.atDigit j i) (f.atDigit (j+1) i) := by
      rw [atDigit,atDigit,Complex.dist_eq,←mul_sub,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg denom_pos.le]
      exact mul_pos denom_pos (zero_lt_one.trans_le hgap)
    exact dist_pos.mp hpos
  · have h : k.val≠j := fun e => hk (Fin.ext e)
    rw [atDigit,atDigit,f.index_step _ _ h]

end Family
end OnePin
