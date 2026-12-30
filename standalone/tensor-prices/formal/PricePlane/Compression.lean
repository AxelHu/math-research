module

public import PricePlane.Words

/-!
# Compressing the uniform type

Factorial comparison gives a largest histogram class without appealing
to asymptotic estimates. The same rarest-case polynomial loss bound
therefore applies to every positive multiplicity m.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Fintype

theorem factorial_tangent {m : ℕ} (hm : 0 < m) (k : ℕ) :
    m.factorial * m^k ≤ k.factorial * m^m := by
  rcases le_total m k with h|h
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      rw [pow_succ, Nat.factorial_succ]
      calc
        _ = m * (m.factorial * m ^ k) := by ring
        _ ≤ (k+1) * (k.factorial * m ^ m) :=
          Nat.mul_le_mul (Nat.le_succ_of_le hk) ih
        _ = _ := by ring
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih =>
      apply Nat.le_of_mul_le_mul_right _ hm
      rw [Nat.factorial_succ] at ih
      calc
        _ = m.factorial * m ^ (k+1) := by rw [pow_succ, mul_assoc]
        _ ≤ _ := ih
        _ ≤ m * k.factorial * m ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
        _ = _ := by ring

variable {I H : Type*} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]

theorem maximal (v : H → I) {m : ℕ} (hm : 0 < m)
    (hv : ∀ i, card (Slots v i) = m) (w : H → I) : card (Words w) ≤ card (Words v) := by
  have h := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => factorial_tangent hm (card (Slots w i)))
  have hn : card H = card I * m := by simpa [hv,mul_comm] using (slot_sum v).symm
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.prod_pow_eq_pow_sum,slot_sum,Finset.prod_const,← pow_mul,Finset.card_univ,
    Nat.mul_comm m,← hn] at h
  have h₁ : (∏ i, (card (Slots v i)).factorial) ≤ ∏ i, (card (Slots w i)).factorial := by
    simp only [hv,Finset.prod_const,Finset.card_univ]
    exact Nat.le_of_mul_le_mul_right h (pow_pos hm _)
  apply Nat.le_of_mul_le_mul_right _ (Finset.prod_pos (s := Finset.univ)
    (fun i _ => Nat.factorial_pos (card (Slots v i))))
  rw [word_count v,← word_count w]
  exact Nat.mul_le_mul_left _ h₁

omit [DecidableEq H] in
theorem large_fiber [Nonempty I] (f : H → I) :
    ∃ i, card H ≤ card I * card (Slots f i) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => card (Slots f i))
    Finset.univ_nonempty
  refine ⟨i,?_⟩
  have h := Finset.sum_le_sum hi
  simpa [slot_sum] using h

theorem compression (v : H → I) {m : ℕ} (hm : 0 < m)
    (hv : ∀ i, card (Slots v i) = m) :
    card I ^ card H ≤ (card H + 1) ^ card I * card (Words v) := by
  obtain ⟨i,hi⟩ := large_fiber (histogram (I := I) (H := H))
  have hw : card (Slots (histogram (I := I) (H := H)) i) ≤ card (Words v) := by
    rcases isEmpty_or_nonempty (Slots (histogram (I := I) (H := H)) i) with he|⟨w,hw⟩
    · simp [card_eq_zero]
    · subst i
      exact maximal v hm hv w
  simpa only [card_fun,card_fin] using hi.trans (Nat.mul_le_mul_left _ hw)

theorem standard (m : ℕ) (i : I) : card (Slots (Prod.fst : I × Fin m → I) i) = m := by
  let e : Slots (Prod.fst : I × Fin m → I) i ≃ Fin m :=
    { toFun := fun a => a.val.2
      invFun := fun b => ⟨(i,b),rfl⟩
      left_inv := by rintro ⟨⟨j,b⟩,hj⟩; change j = i at hj; subst j; rfl
      right_inv := fun _ => rfl }
  exact (card_congr e).trans (card_fin m)

end PhasePrices.Plane
