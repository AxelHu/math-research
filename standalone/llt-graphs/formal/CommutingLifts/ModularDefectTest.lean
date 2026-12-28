module
public import CommutingLifts.ModularDefectGlobalExact

/-!
# The explicit double sum vanishes exactly when one local test passes at every vertex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants

namespace Board

variable {n m : ℕ}


/-- A vertex with at least two incoming edges forces the preceding indegree
to have risen by exactly one. -/
def passes (n : ℕ) (d : ℕ → ℕ) :=
  ∀ k, k+2 < n → 2 ≤ d (k+2) → d (k+1) = d k + 1

variable {d : ℕ → ℕ} (hd : Shape n d)

include hd in
theorem vanishing (he : cost n d = 0) : passes n d := by
  intro k hk ht
  have v := single_le_sum (f := fun i => columnCost d (i+1)) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (show k+1 < n-1 by omega))
  have ec : columnCost d (k+2) = 0 := Nat.eq_zero_of_le_zero (v.trans he.le)
  have h := (total_zero _ _).mp ec 0 ht
  change losses d ((k+2)-(0+1)) = 0 at h
  rw [show k+2-(0+1) = k+1 by omega,losses,Nat.add_sub_cancel] at h
  have := hd.slope k (k+1) (by omega) (by omega)
  omega

include hd in
theorem earlier_loss (ok : passes n d) (t J : ℕ) (hj : J < n) (e : t+2 ≤ d J) :
    losses d (J-(t+1)) = 0 := by
  induction t generalizing J with
  | zero =>
    have := hd.bound J hj
    obtain ⟨k,rfl⟩ : ∃ k, J = k+2 := ⟨J-2,by omega⟩
    rw [show k+2-(0+1) = k+1 by omega,losses,Nat.add_sub_cancel,ok k hj e,Nat.sub_self]
  | succ t ih =>
    have := hd.bound J hj
    have := hd.slope (J-1) J (by omega) hj
    rw [show J-(t+1+1) = (J-1)-(t+1) by omega]
    exact ih (J-1) (by omega) (by omega)

include hd in
theorem cost_test : cost n d = 0 ↔ passes n d := by
  refine ⟨vanishing hd,fun ok => ?_⟩
  refine sum_eq_zero (fun i hi => (total_zero _ _).mpr (fun t ht => ?_))
  rw [mem_range] at hi
  exact earlier_loss hd ok t (i+1) (by omega) ht

include hd in
theorem small (hn : n ≤ 3) : passes n d := by
  intro k hk h
  have := hd.bound k (by omega)
  have := hd.bound (k+1) (by omega)
  have := hd.slope (k+1) (k+2) (by omega) hk
  omega

end Board

end ModularDefect

end
end CommutingLifts
