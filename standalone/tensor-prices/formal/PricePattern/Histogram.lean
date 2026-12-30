module

public import PriceCore.Basic

/-! Histogram coefficients in arbitrary characteristic. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Pattern




variable {B I R : Type*}

/-- A histogram records one count per block word. Each count fits
in the same alphabet, even when some counts cannot occur together. -/
abbrev Hist (B : Type*) (l : ℕ) := B → Fin (l + 1)

theorem hist_card (B : Type*) [Fintype B] [DecidableEq B] (l : ℕ) :
    Fintype.card (Hist B l) = (l + 1) ^ Fintype.card B := by
  simp [Hist]

variable [Fintype I] [DecidableEq B]

def counts (x : I → B) : Hist B (Fintype.card I) :=
  fun b => ⟨(Finset.univ.filter fun i => x i = b).card,
    Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

variable [Fintype B] [CommMonoid R]

def monomial (a : B → R) {l : ℕ} (h : Hist B l) : R :=
  ∏ b, a b ^ (h b).val

theorem monomial_counts (a : B → R) (x : I → B) :
    monomial a (counts x) = ∏ i, a (x i) := by
  refine Eq.trans ?_ (Finset.univ.prod_fiberwise x (fun i => a (x i)))
  apply Finset.prod_congr rfl
  intro b _
  symm
  apply Finset.prod_eq_pow_card
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

end Pattern
end PhasePrices
