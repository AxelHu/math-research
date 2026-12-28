module
public import CommutingLifts.CumulantsPaths

/-!
# Sharp path counts and simultaneous selection of edge pairs
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Paths

open Finset

/-- Read a path backwards. A strict inversion of the original filling is
an increase in this order.  The argument n counts edges. -/
def cost (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (if x 0 < x 1 then 1 else 0) + cost (fun i => x (i+1)) n

theorem two_edges (n : ℕ) (x : ℕ → ℕ) :
    cost x (n+2) = (if x 0 < x 1 then 1 else 0) +
      (if x 1 < x 2 then 1 else 0) + cost (fun i => x (i+2)) n := by
  rw [cost, cost, add_assoc]

theorem inv_lower (n : ℕ) (x : ℕ → ℕ)
    (h : ∀ i, i+2 ≤ n → x i < x (i+2)) : n / 2 ≤ cost x n := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    match n with
    | 0 => exact Nat.zero_le _
    | 1 => exact Nat.zero_le _
    | n+2 =>
      have htail := ih n (by omega) (fun i => x (i+2)) (by
        intro i hi
        exact h (i+2) (by omega))
      have hx : x 0 < x 2 := h 0 (by omega)
      rw [two_edges]
      split_ifs <;> omega

theorem inv_attained (n : ℕ) (x : ℕ → ℕ)
    (h : ∀ i, i+2 ≤ n → x (i+2) = x i + 1)
    (hb : 1 ≤ n → x 1 ≤ x 0) : cost x n = n / 2 := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 =>
      rw [cost, ite_eq_right (not_lt.mpr (hb le_rfl)), cost]
    | n+2 =>
      have hx : x 2 = x 0 + 1 := h 0 (by omega)
      have hb' := hb (by omega)
      have htail := ih n (by omega) (fun i => x (i+2)) (by
        intro i hi
        exact h (i+2) (by omega)) (by
        intro hn
        have hh : x 3 = x 1 + 1 := h 1 (by omega)
        change x 3 ≤ x 2
        omega)
      rw [two_edges, htail]
      split_ifs <;> omega

/-- An adjacency at an odd edge splits an even path into two odd paths
without changing the number of disjoint edge pairs needed. -/
theorem delete_horizontal (n a b : ℕ) (hs : 2*n = (2*a+1)+(2*b+1)) :
    (2*n-1)/2 = (2*a+1-1)/2 + (2*b+1-1)/2 := by omega


variable {P : Type*} (length : P → ℕ)

/-- Select the two edges of each disjoint pair in a family of paths. -/
def select :
    ((p : P) × Fin (length p / 2)) × Bool → ((p : P) × Fin (length p))
  | (⟨p,i⟩, false) => ⟨p, ⟨2*i.val, by omega⟩⟩
  | (⟨p,i⟩, true) => ⟨p, ⟨2*i.val+1, by omega⟩⟩

theorem disjoint : Function.Injective (select length) := by
  rintro ⟨⟨p,i⟩,b⟩ ⟨⟨q,j⟩,c⟩ h
  have hp : p = q := by
    cases b <;> cases c <;> exact congrArg Sigma.fst h
  subst q
  cases b <;> cases c <;> simp [select] at h ⊢ <;> omega

theorem pair_count [Fintype P] :
    Fintype.card ((p : P) × Fin (length p / 2)) = ∑ p, length p / 2 := by
  simp [Fintype.card_sigma]


end Paths

end Cumulants

end
end CommutingLifts
