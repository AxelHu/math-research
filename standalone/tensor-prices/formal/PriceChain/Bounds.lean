module
public import PriceChain.Count
public import PriceChain.Evaluate

@[expose] public section

/-!
# Bounds for abstract power pairings

The auxiliary domains need not themselves have the target dimension.
Only the original spaces recording the trajectories enter the bounds.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E T X Y : Type*} [Field K] [CharP K 2] [Finite K]
    [AddCommGroup E] [Module K E] [AddCommGroup T] [Module K T]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K E] [FiniteDimensional K X] [FiniteDimensional K Y]
    {B : Series K E} {D : Series K T} {C : Form K X} {G : Form K Y} {n : ℕ}

theorem fixed_size (R : Record B C) (hs : ∀ j, (B j).IsSymm)
    (h : Equivalent (join (base K n) B) (join (twist K n) B)) :
    n * (n-1) / 2 ≤ finrank K X :=
  R.total hs (fun _ hk => every_length B hs h hk)

theorem different_size (R : Record B C) (S : Record D G) (hs : ∀ j, (B j).IsSymm)
    (hb : ∃ m, ∀ i, m ≤ i → B i = 0) (hd : ∃ m, ∀ i, m ≤ i → D i = 0)
    (he : finrank K X = finrank K Y)
    (h : Equivalent (join (base K n) B) (join (twist K n) D)) :
    n-1 ≤ finrank K X ∧ n-1 ≤ finrank K Y := by
  by_cases hn : n < 2
  · omega
  let k := n - 2
  have hk : k+2 ≤ n := by omega
  obtain ⟨x,hx⟩ := exists_rep (base_symm (K := K) (n := n) (k+1))
  have hne := force_nonzero (hs (k+1)) h hx (fun _ hz => by
    rw [delta_base hk hx,delta_twist hk hz]
    exact one_ne_zero)
  rcases hne with ⟨u,hu⟩ | ⟨v,hv⟩
  · have h' := R.nonzero (show B k ≠ 0 by intro h0; rw [h0] at hu; exact hu rfl)
      hb.choose_spec
    omega
  have h' := S.nonzero (show D k ≠ 0 by intro h0; rw [h0] at hv; exact hv rfl)
    hd.choose_spec
  omega

end
end PhasePrices.Chain
