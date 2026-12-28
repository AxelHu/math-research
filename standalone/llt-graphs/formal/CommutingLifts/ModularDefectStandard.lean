module
public import CommutingLifts.ModularDefectBallot

/-!
# Genuine standard Young tableaux on the cells of a partition
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv Cumulants Cumulants.Alternant

namespace Tableau

variable {n m : ℕ} {lam : Fin m → ℕ}
    {w u : Fin n → Fin m} {σ : Perm (Fin m)}
    {c : Fin n} {a b : Fin m} {S : Finset (Fin n × Fin n)}


abbrev Cell (lam : Fin m → ℕ) := (i : Fin m) × Fin (lam i)

/-- Assign labels 0,...,n-1 bijectively to the cells. Cells weakly southeast
have weakly larger labels. The diagram is in English convention. -/
abbrev SYT (lam : Fin m → ℕ) (n : ℕ) :=
  {T : Fin n ≃ Cell lam // ∀ i j, (T i).1 ≤ (T j).1 →
    (T i).2.val ≤ (T j).2.val → i ≤ j}

def row (T : SYT lam n) (i : Fin n) := (T.val i).1

def put (h : Ballot lam w) (i : Fin n) : Cell lam :=
  ⟨w i,removed w i.val (w i),place_lt h i⟩

theorem increasing (h : Ballot lam w) (i j : Fin n)
    (hr : (put h i).1 ≤ (put h j).1)
    (hc : (put h i).2.val ≤ (put h j).2.val) : i ≤ j := by
  change w i ≤ w j at hr
  change removed w i.val (w i) ≤ removed w j.val (w j) at hc
  by_contra! e
  have k := h.2 i.val i.isLt.le hr
  have g := earlier w e
  omega

theorem put_bijective (h : Ballot lam w) : Function.Bijective (put h) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro i j he
    exact le_antisymm (increasing h i j (by rw [he]) (by rw [he]))
      (increasing h j i (by rw [he]) (by rw [he]))
  · simp only [Cell,Fintype.card_sigma,Fintype.card_fin,← h.1]
    rw [mass,Fintype.card_fin]

def ofWord (h : Ballot lam w) : SYT lam n :=
  ⟨Equiv.ofBijective (put h) (put_bijective h),increasing h⟩

@[simp] theorem row_ofWord (h : Ballot lam w) : row (ofWord h) = w := rfl

variable (T : SYT lam n)

theorem ordered_cells (u v : Cell lam) (hr : u.1 ≤ v.1) (hc : u.2.val ≤ v.2.val) :
    T.val.symm u ≤ T.val.symm v :=
  T.property _ _ (by simpa using hr) (by rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply];exact hc)

theorem by_cells (t : ℕ) (i : Fin m) : removed (row T) t i =
    ∑ j : Fin (lam i), if (T.val.symm ⟨i,j⟩).val < t then 1 else 0 := by
  unfold removed row
  rw [← Equiv.sum_comp T.val.symm (fun x =>
    if x.val < t ∧ (T.val x).1 = i then 1 else 0),Fintype.sum_sigma]
  simp only [Equiv.apply_symm_apply]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro k _ e
    simp [e]

theorem row_content : freq (row T) = lam := by
  funext i
  rw [← removed_full,by_cells]
  simp

theorem row_ballot (ha : Antitone lam) : Ballot lam (row T) := by
  refine ⟨row_content T,?_⟩
  intro t _ i j hij
  rw [by_cells,by_cells]
  let f : Fin (lam j) → Fin (lam i) := Fin.castLE (ha hij)
  have inj : Function.Injective f := fun x y h => Fin.ext (congrArg (Fin.val (n := lam i)) h)
  trans ∑ k : Fin (lam j), if (T.val.symm ⟨i,f k⟩).val < t then 1 else 0
  · apply sum_le_sum
    intro k _
    have he := ordered_cells T ⟨i,f k⟩ ⟨j,k⟩ hij le_rfl
    split_ifs <;> omega
  · rw [← sum_image (f := fun k : Fin (lam i) =>
      if (T.val.symm ⟨i,k⟩).val < t then 1 else 0) inj.injOn]
    exact sum_le_sum_of_subset (subset_univ _)

end Tableau

end ModularDefect

end
end CommutingLifts
