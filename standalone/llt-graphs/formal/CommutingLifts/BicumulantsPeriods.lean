module
public import CommutingLifts.BicumulantsCycles
public import CommutingLifts.BicumulantsNode
public import CommutingLifts.BicumulantsWedge

/-!
# The order conditions in terms of the original colors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Restrictions Equiv Scale Node
namespace Wedge
variable {h v s : ℕ} (W : Wedge h v s)
  (d : Fin h → ℕ) (e : Fin v → ℕ) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)

def periods : Scale s where
  axis i := (W.equiv.symm i).isLeft
  order i := Sum.elim d e (W.equiv.symm i)
  pos i := by
    cases W.equiv.symm i with
    | inl j => exact hd j
    | inr j => exact he j

theorem col_inj : Function.Injective W.col :=
  Option.map_injective (W.equiv.injective.comp Sum.inl_injective)

theorem row_inj : Function.Injective W.row :=
  Option.map_injective (W.equiv.injective.comp Sum.inr_injective)

variable {C : Type*} [Fintype C]

def allowed {n : ℕ} (c : C → Clr n) (ht : C → ℕ) (f : Fin n → ℕ) :=
  ∀ i l, f i ∣ #{j | c j = some i ∧ ht j = l}

theorem col_allowed {c : C → Clr h} {ht : C → ℕ} (hc : allowed c ht d) :
    Cycles.admissible (W.periods d e hd he) (W.col ∘ c) ht := by
  intro i l
  obtain ⟨j,rfl⟩ := W.equiv.surjective i
  cases j with
  | inl j =>
    have h (k) : W.col (c k) = some (W.equiv (.inl j)) ↔ c k = some j :=
      show W.col (c k) = W.col (some j) ↔ _ from W.col_inj.eq_iff
    simpa [periods,h] using hc j l
  | inr j =>
    have h (k) : W.col (c k) ≠ some (W.equiv (.inr j)) := by
      cases c k <;> simp [col]
    simp [h]

theorem row_allowed {c : C → Clr v} {ht : C → ℕ} (hr : allowed c ht e) :
    Cycles.admissible (W.periods d e hd he) (W.row ∘ c) ht := by
  intro i l
  obtain ⟨j,rfl⟩ := W.equiv.surjective i
  cases j with
  | inl j =>
    have h (k) : W.row (c k) ≠ some (W.equiv (.inl j)) := by
      cases c k <;> simp [row]
    simp [h]
  | inr j =>
    have h (k) : W.row (c k) = some (W.equiv (.inr j)) ↔ c k = some j :=
      show W.row (c k) = W.row (some j) ↔ _ from W.row_inj.eq_iff
    simpa [periods,h] using hr j l

end Wedge

end Bicumulants

end
end CommutingLifts
