module
public import CommutingLifts.PowerBridgeDifferential
public import CommutingLifts.PowerBridgeDivided

/-!
# Exterior coordinates before and after projection to common spectra
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PowerBridge

open Finset
open scoped Classical

namespace Descent

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  (z : ι → R) (o : ι → Finset ι → Bool)
  (Y A : ι → ι → R) (F : Finset ι → Finset ι → R)

def sign (o : ι → Finset ι → Bool) (i : ι) (S : Finset ι) : R :=
  if o i S then -1 else 1

/-- Contract two possibly different exterior slots. -/
def contract (S T : Finset ι) : R :=
  ∑ i, if i ∈ S then 0 else
    ∑ j, if j ∈ T then 0 else
      sign o i S * sign o j T * Y i j * Divided.delta z (z i) (z j) Sᶜ.toList *
        F (insert i S) (insert j T)

/-- Insert two slots. The product on the right only uses the old left roots. -/
def wedge (S T : Finset ι) : R :=
  ∑ i, if i ∈ S then
    ∑ j, if j ∈ T then
      sign o i (S.erase i) * sign o j (T.erase j) * A i j *
        Lines.gap z j (S.erase i) * F (S.erase i) (T.erase j) else 0
    else 0

def diag {α : Type*} (G : α → α → R) (i : α) := G i i

theorem contract_diag :
    diag (contract z o Y F) = Lines.del z (diag Y) (diag F) := by
  funext S
  unfold diag contract Lines.del
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [hi, Lines.down]
  rw [ite_eq_right hi, sum_eq_single i]
  · simp only [ite_eq_right hi, Divided.retained z S i i hi hi, ite_true,
      Lines.down, sign]
    split <;> ring
  · intro j _ h
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj]
    rw [ite_eq_right hj, Divided.retained z S i j hi hj, ite_eq_right (Ne.symm h)]
    ring
  · simp

theorem wedge_diag :
    diag (wedge z o A F) = Lines.hom z (diag A) (diag F) := by
  funext S
  unfold diag wedge Lines.hom
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, sum_eq_single i]
    · simp only [ite_eq_left hi, Lines.up, sign]
      split <;> ring
    · intro j _ h
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj, Lines.gap_zero z j _ (mem_erase.mpr ⟨h, hj⟩)]
        ring
      · rw [ite_eq_right hj]
    · simp
  · simp [hi, Lines.up]

theorem homotopy (S : Finset ι) :
    contract z o Y (wedge z o A F) S S + wedge z o A (contract z o Y F) S S =
      Lines.entry z (diag Y) (diag A) * F S S := by
  change diag (contract z o Y (wedge z o A F)) S +
    diag (wedge z o A (contract z o Y F)) S = _
  rw [contract_diag, wedge_diag, wedge_diag, contract_diag]
  exact Lines.homotopy z (diag Y) (diag A) (diag F) S

end Descent

end PowerBridge

end
end CommutingLifts
