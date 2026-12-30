module
public import PriceChain.PowerRank
public import PriceChain.Odd

@[expose] public section

/-!
# Lower bounds for the entire rank sequence after reduction

Both forms are restricted to a subspace of the original alphabet.
All power ranks of its successor are forced simultaneously, for
any permitted complement in the trajectory construction.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K X Y U V : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] {C D : Form K X} {G H : Form K Y} {n : ℕ}
    [FiniteDimensional K U] [FiniteDimensional K V]

theorem Trim.fixed_profile [Finite K] [CharP K 2] (s : Trim C D n U)
    (h : Congruent (block (base K n 0) C) (block (base K n 1) D)
      (block (twist K n 0) C) (block (twist K n 1) D)) (j : ℕ) :
    (n-j) * (n-j-1) / 2 ≤ finrank K (LinearMap.range (s.op ^ j : End K U)) := by
  have he := s.transport s (base_regular K n) (twist_regular K n) h
  exact s.regular.rank_staircase (fun _ hk => every_length _ s.regular.symm_at he hk) j

theorem Trim.moving_profile [Finite K] [CharP K 2] (s : Trim C D n U) (t : Trim G H n V)
    (h : Congruent (block (base K n 0) C) (block (base K n 1) D)
      (block (twist K n 0) G) (block (twist K n 1) H)) (j : ℕ) :
    n-1-j ≤ finrank K (LinearMap.range (s.op ^ j : End K U)) ∧
    n-1-j ≤ finrank K (LinearMap.range (t.op ^ j : End K V)) := by
  by_cases hk : 2 ≤ n
  · have he := s.transport t (base_regular K n) (twist_regular K n) h
    obtain ⟨hl,hr⟩ := both_nonzero s.regular.symm_at he (k := n-2) (by omega)
    rw [show n-1 = n-2+1 by omega]
    exact ⟨s.regular.rank_chain hl j,t.regular.rank_chain hr j⟩
  omega

theorem Trim.odd_profile [FiniteDimensional K X] [FiniteDimensional K Y]
    {ν : K} (s : Trim C D n U) (t : Trim G H n V) (hn : 0 < n)
    (hv : ¬ IsSquare ν) (h : Scaled (base K n) ν C D G H) (j : ℕ) :
    n-j ≤ finrank K (LinearMap.range (s.op ^ j : End K U)) ∧
    n-j ≤ finrank K (LinearMap.range (t.op ^ j : End K V)) := by
  obtain ⟨hl,hr,_⟩ := regular_different (base_regular K n) (singleLeading K hn)
    (by rw [finrank_self]; exact odd_one) hv h
  have h₁ := s.regular.rank_chain (s.nonzero hl) j
  have h₂ := t.regular.rank_chain (t.nonzero hr) j
  omega

end
end PhasePrices.Chain
