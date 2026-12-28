module
public import CommutingLifts.ModularDefectStepColumn
public import CommutingLifts.ModularDefectTelescoping
public import CommutingLifts.ModularDefectLocal

/-!
# The global weighted-descent inequality in arbitrary finite alphabets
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


open Polynomial

variable {d : ℕ → ℕ} {J : ℕ} {lam : Fin m → ℕ}

/-- Ordinary unit interval graph specified by its indegrees. -/
def original (n : ℕ) (d : ℕ → ℕ) : Board (Fin n) :=
  fun i j => if i < j ∧ j.val ≤ i.val + d j.val then 1 else 0

/-- Each descent ending at vertex j has weight d j. -/
def consecutive (n : ℕ) (d : ℕ → ℕ) : Board (Fin n) :=
  fun i j => if i.val+1 = j.val then d j.val else 0

theorem stage_first : stage n d 0 = consecutive n d := by
  funext i j
  unfold stage partialColumn consecutive
  split_ifs <;> first | rfl | omega

theorem stage_last : stage n d (n-1) = original n d := by
  funext i j
  unfold stage partialColumn original
  rw [ite_eq_left (by omega)]
  by_cases hj : j.val = n-1 <;> simp [hj]

theorem stage_diff (hj : J+1 < n) :
    (stage n d J).schur lam - (stage n d (J+1)).schur lam =
      errorAt (fun t => (partialColumn n d (J+1) t).schur lam) (d (J+1)) := by
  rw [errorAt, ← compressed_schur d lam hj]
  unfold stage
  ring

variable (hd : Shape n d) (hp : Antitone lam)

include hd hp in
theorem column_positive (hj : J+1 < n) :
    Alternant.Positive 2 ((stage n d J).schur lam - (stage n d (J+1)).schur lam) := by
  rw [stage_diff hj]
  exact error_pos fun _ ht => step_positive hd ht hj hp

include hd hp in
theorem segment_positive {I : ℕ} (hi : I ≤ J) (hj : J ≤ n-1) :
    Alternant.Positive 2 ((stage n d I).schur lam - (stage n d J).schur lam) := by
  induction J, hi using Nat.le_induction with
  | base => rw [sub_self]; exact zero_pos
  | succ j _ ih =>
    have e := sum_pos (ih (by omega)) (column_positive hd hp (J := j) (by omega))
    rwa [sub_add_sub_cancel] at e

include hd hp in
/-- The difference is (q-1)^2 times a polynomial in ℕ[q], for every partition,
including zero padding. No assumptions on availability of any inventory. -/
theorem global_positive :
    Alternant.Positive 2 ((consecutive n d).schur lam - (original n d).schur lam) := by
  rw [← stage_first, ← stage_last]
  exact segment_positive hd hp (Nat.zero_le _) le_rfl

theorem global_steps (hz : d 0 = 0) (hs : ∀ i, i+1 < n → d (i+1) ≤ d i + 1)
    (ha : Antitone lam) :
    ∃ P : ℕ[X], (X-1)^2 * P.map (Nat.castRingHom ℤ) =
      (consecutive n d).schur lam - (original n d).schur lam :=
  global_positive (Shape.of_steps hz hs) ha

end Board

end ModularDefect

end
end CommutingLifts
