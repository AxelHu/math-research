module
public import PriceChain.Leading
public import PriceChain.Pencil

@[expose] public section

/-!
# A nonsquare change of the distinguished chain

The following statements hold over any field supporting the indicated
nonsquare. A common auxiliary cannot implement the change. If the two
auxiliaries are different, their individual top pairings are nonzero
and each original space has dimension at least n. The same assertions
hold for any odd number of distinguished copies.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E U X Y : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup U] [Module K U] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K U]
    [FiniteDimensional K X] [FiniteDimensional K Y]
    {A : Series K E} {P : End K E} {B : Form K U}
    {C D : Form K X} {G H : Form K Y} {ν : K} {n : ℕ}

def Scaled (A : Series K E) (ν : K) (C D : Form K X) (G H : Form K Y) :=
  Congruent (block (A 0) C) (block (A 1) D)
    (block (ν • A 0) G) (block (ν • A 1) H)

theorem regular_fixed (r : Regular A P n) (L : Leading (A (n-1)) B)
    (ho : Odd (finrank K U)) (hv : ¬ IsSquare ν) :
    ¬ Scaled A ν C D C D := by
  intro h
  have hn : ν ≠ 0 := fun e => hv (e ▸ IsSquare.zero)
  obtain ⟨e,he⟩ := extract_pencil r (r.scale hn) h
  exact hv (L.fixed ho (moments_symm C D n (n-1)) e.toLinearMap (he (n-1)))

theorem regular_different (r : Regular A P n) (L : Leading (A (n-1)) B)
    (ho : Odd (finrank K U)) (hv : ¬ IsSquare ν) (h : Scaled A ν C D G H) :
    moments C D n (n-1) ≠ 0 ∧ moments G H n (n-1) ≠ 0 ∧
    n ≤ finrank K X ∧ n ≤ finrank K Y := by
  have hn : ν ≠ 0 := fun e => hv (e ▸ IsSquare.zero)
  obtain ⟨e,he⟩ := extract_pencil r (r.scale hn) h
  obtain ⟨hl,hr⟩ := L.both (B := moments C D n (n-1)) (D := moments G H n (n-1)) ho hv e
    (he (n-1))
  have h1 := (traceRecord C D n).nonzero hl (moments_stop C D n).choose_spec
  have h2 := (traceRecord G H n).nonzero hr (moments_stop G H n).choose_spec
  exact ⟨hl,hr,by omega,by omega⟩

theorem nonsquare_fixed (hn : 0 < n) (hv : ¬ IsSquare ν) :
    ¬ Scaled (base K n) ν C D C D :=
  regular_fixed (base_regular K n) (singleLeading K hn)
    (by rw [finrank_self]; exact odd_one) hv

theorem nonsquare_different (hn : 0 < n) (hv : ¬ IsSquare ν)
    (h : Scaled (base K n) ν C D G H) :
    n ≤ finrank K X ∧ n ≤ finrank K Y :=
  (regular_different (base_regular K n) (singleLeading K hn)
    (by rw [finrank_self]; exact odd_one) hv h).2.2

variable {I : Type*} [Fintype I]

theorem odd_fixed (hn : 0 < n) (hv : ¬ IsSquare ν) (ho : Odd (Fintype.card I)) :
    ¬ Scaled (copies I (base K n)) ν C D C D :=
  regular_fixed ((base_regular K n).copies I) (manyLeading K I hn)
    (by rw [finrank_pi]; exact ho) hv

theorem odd_different (hn : 0 < n) (hv : ¬ IsSquare ν) (ho : Odd (Fintype.card I))
    (h : Scaled (copies I (base K n)) ν C D G H) :
    n ≤ finrank K X ∧ n ≤ finrank K Y :=
  (regular_different ((base_regular K n).copies I) (manyLeading K I hn)
    (by rw [finrank_pi]; exact ho) hv h).2.2

end
end PhasePrices.Chain
