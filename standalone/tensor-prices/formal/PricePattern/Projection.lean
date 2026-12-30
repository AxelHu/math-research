module

public import PricePattern.Histogram

/-! Recovering a table by a product of local coordinate functionals. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Pattern




variable {A E X Y ι L k : Type*} [Fintype A] [Fintype E] [Fintype ι]
variable [DecidableEq L] [CommSemiring k]

/-- The positions of the original tensor see only their local address
and padding strings, with no joint predicate on positions. -/
def slice (letter : ι → A × E → L) (addr : A × E)
    (t : A → E → X → k) (x : X) : k :=
  ∑ ae : A × E, (∏ i, if letter i ae = letter i addr then 1 else 0) *
    t ae.1 ae.2 x

theorem slice_eq (letter : ι → A × E → L)
    (sep : Function.Injective fun ae i => letter i ae)
    (addr : A × E) (t : A → E → X → k) (x : X) :
    slice letter addr t x = t addr.1 addr.2 x := by
  unfold slice
  rw [Fintype.sum_eq_single addr]
  · simp
  · intro ae hne
    have no : ¬ ∀ i, letter i ae = letter i addr := fun h => hne (sep (funext h))
    simp [Finset.prod_boole,no]

omit [Fintype ι] in
/-- Point separation on a single word implies separation on two strings
of arbitrary lengths, using each party's own letters only. -/
theorem strings {C D P : Type*} (readout : ι → C → Y)
    (sep : Function.Injective fun c i => readout i c) :
    Function.Injective fun (ae : (D → C) × (P → C)) i =>
      ((fun j => readout i (ae.1 j)), (fun j => readout i (ae.2 j))) := by
  intro a b hab
  apply Prod.ext
  · funext j
    exact sep (funext fun i => congrFun (congrArg Prod.fst (congrFun hab i)) j)
  · funext j
    exact sep (funext fun i => congrFun (congrArg Prod.snd (congrFun hab i)) j)

end Pattern
end PhasePrices
