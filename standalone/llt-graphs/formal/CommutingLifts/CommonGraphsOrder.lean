module
public import CommutingLifts.CommonGraphsPull
public import CommutingLifts.CommonGraphsCondition
public import Mathlib.Data.Finset.Sort

/-!
# Placing a chosen pair in front of an ordered complement
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

open Net
variable {n : ℕ}

def others (σ : Perm (Fin (n+2))) (i : Fin n) := σ i.succ.succ

theorem others_inj (σ : Perm (Fin (n+2))) : Function.Injective (others σ) :=
  fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ (σ.injective h))

theorem others_image (σ : Perm (Fin (n+2))) :
    univ.image (others σ) = drop univ (σ 0) (σ 1) := by
  ext i
  simp only [mem_image,mem_univ,true_and,in_drop]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨σ.injective.ne (Fin.succ_ne_zero _),σ.injective.ne (by
      intro e; exact Fin.succ_ne_zero j (Fin.succ_injective _ e))⟩
  intro h
  obtain ⟨j,rfl⟩ := σ.surjective i
  cases j using Fin.cases with
  | zero => exact (h.1 rfl).elim
  | succ j =>
    cases j using Fin.cases with
    | zero => exact (h.2 rfl).elim
    | succ j => exact ⟨j,rfl⟩

theorem extraction {a b : Fin (n+2)} (hab : a < b) :
    ∃ σ : Perm (Fin (n+2)), Extract σ ∧ σ 0 = a ∧ σ 1 = b := by
  let s := drop univ a b
  have hc : s.card=n := by
    rw [show s = univ \ ({a,b} : Finset (Fin (n+2))) from rfl,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair hab.ne]
    omega
  let f := s.orderEmbOfFin hc
  have hf (i : Fin n) : f i ≠ a ∧ f i ≠ b := (in_drop.mp (s.orderEmbOfFin_mem hc i)).2
  let g := addTwo a b f
  have hg : Function.Injective g := by
    intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => exact (hab.ne h).elim
        | succ j => exact ((hf j).1 h.symm).elim
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hab.ne h.symm).elim
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j => exact ((hf j).2 h.symm).elim
      | succ i =>
        cases j using Fin.cases with
        | zero => exact ((hf i).1 h).elim
        | succ j =>
          cases j using Fin.cases with
          | zero => exact ((hf i).2 h).elim
          | succ j => exact congrArg (fun t : Fin n => t.succ.succ) (f.injective h)
  let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  exact ⟨σ,⟨hab,f.strictMono⟩,rfl,rfl⟩

end CommonGraphs

end
end CommutingLifts
