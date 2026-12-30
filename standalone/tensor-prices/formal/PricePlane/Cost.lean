module

public import PricePlane.Sorting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exact logarithmic accounting for collinear programming

The full exterior register has dimension exactly twice the retained
program register. The returned EPR cancels all but the log 2 expense.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Real Fintype

theorem program_charge (B : Type*) [Fintype B] [Nonempty B]
    {d : ℕ} (hd : 0 < d) (n : ℕ) (a b lam : ℝ) :
    a * log (card (Finset B)) + b * log (card (Finset B)) -
      (a+b) * log (programSize B) +
      lam * (log ((d : ℝ)^n) + log √((d : ℝ)^n)) =
      (a+b) * log 2 + (3/2) * lam * n * log d := by
  have hp : 0 < programSize B := pow_pos (by decide : 0 < (2 : ℕ)) _
  rw [← program_twice, Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num)
    (Nat.cast_ne_zero.mpr hp.ne'),log_sqrt (by positivity),log_pow]
  ring

def deficit (q n h : ℕ) := (n : ℝ) * log q - log h

theorem projection_loss {q h : ℕ} (hq : 0 < q) (hh : 0 < h) (n : ℕ) (lam : ℝ) :
    lam * log (1 / √((h : ℝ)/q^n)) = (lam/2) * deficit q n h := by
  rw [one_div,log_inv,log_sqrt (by positivity),log_div (by positivity)
    (by positivity),log_pow,deficit]
  ring

variable {I H : Type*} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] [Nonempty I]

theorem bounds (v : H → I) {m : ℕ} (hm : 0 < m)
    (hv : ∀ i, card (Slots v i) = m) :
    0 ≤ deficit (card I) (card H) (card (Words v)) ∧
    deficit (card I) (card H) (card (Words v)) ≤ card I * log ((card H : ℝ)+1) := by
  have hh : 0 < card (Words v) := card_pos_iff.mpr ⟨⟨v,rfl⟩⟩
  have hi := card_pos (α := I)
  unfold deficit
  constructor
  · apply sub_nonneg.mpr
    rw [← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast ((card_subtype_le (fun w : H → I => histogram w = histogram v)).trans_eq
      card_fun)
  · apply sub_le_iff_le_add.mpr
    rw [← log_pow,← log_pow,← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    exact_mod_cast compression v hm hv

def typeSize (I : Type*) [Fintype I] [DecidableEq I] (m : ℕ) :=
  card (Words (Prod.fst : I × Fin m → I))

theorem typeSize_pos (I : Type*) [Fintype I] [DecidableEq I] (m : ℕ) :
    0 < typeSize I m := card_pos_iff.mpr ⟨⟨Prod.fst,rfl⟩⟩

theorem typeSize_formula (I : Type*) [Fintype I] [DecidableEq I] (m : ℕ) :
    typeSize I m * m.factorial ^ card I = (card I * m).factorial := by
  simpa [typeSize,standard] using word_count (Prod.fst : I × Fin m → I)

theorem typeSize_bounds (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    {m : ℕ} (hm : 0 < m) :
    0 ≤ deficit (card I) (card I * m) (typeSize I m) ∧
    deficit (card I) (card I * m) (typeSize I m) ≤
      card I * log (((card I * m : ℕ) : ℝ)+1) := by
  simpa [typeSize] using bounds Prod.fst hm (standard (I := I) m)

end PhasePrices.Plane
