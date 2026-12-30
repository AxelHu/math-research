module
public import CommutingLifts.FusionMinorsMove

/-!
# Independence of advancing part of a fixed elimination radius
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionMinors

open Finset
open scoped Classical

namespace Balls

variable {ι : Type*}

def Off (D E : ι → ι → ℤ) (w : ι) : Prop :=
    ∀ i j, i ≠ w → j ≠ w → D i j = E i j

theorem Off.run_eq {D E : ι → ι → ℤ} {w : ι} (h : Off D E w)
    {L : List (ι × ℤ)} (hL : ∀ p ∈ L, p.1 ≠ w) :
    Off (run D L) (run E L) w := by
  induction L generalizing D E with
  | nil => exact h
  | cons hd L ih =>
    obtain ⟨v,s⟩ := hd
    have hv : v ≠ w := hL (v,s) (by simp)
    rw [run, run]
    apply ih _ (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    intro i j hi hj
    unfold jump
    rw [h i j hi hj, h i v hi hv, h j v hj hv]

theorem same_label {D : ι → ι → ℤ} (hD : ∀ i j, D i j = D j i)
    {w : ι} {r k : ℤ} (hk : 0 ≤ k)
    {L : List (ι × ℤ)} (hs : Separated D w r L)
    {tail : List (ι × ℤ)} (ht : ∀ p ∈ tail, p.1 ≠ w) :
    Off (run (run (shrink D w r) L) ((w,k) :: tail))
        (run (run D L) ((w,k+r) :: tail)) w := by
  rw [move hD hs]
  simp only [run]
  apply Off.run_eq _ ht
  intro i j hi hj
  simp only [jump, shrink, hi, hj, ite_false, ite_true]
  exact absorb _ _ _ _ _ hk

/-- Total slack when a stronger shortening at w is affordable. -/
theorem feasible_step (a r v : ℤ) (hr : 0 ≤ r) (h : v ≤ a-r) :
    v ≤ a ∧ r+v ≤ a := by
  omega

theorem endpoint (D : ι → ι → ℤ) (w : ι) (r : ℤ) (v : ι) (hv : v ≠ w) :
    shrink D w r w v = D w v - r := by
  simp [shrink, hv]

end Balls

end FusionMinors

end
end CommutingLifts
