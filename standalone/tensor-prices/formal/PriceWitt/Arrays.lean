module

public import PriceWitt.Projection
public import PricePolar.Characters

/-! Simultaneous row and column characters of bounded exponent arrays. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt

open PhasePrices.Polar AddMonoidAlgebra Finset

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]

local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

open scoped Classical

variable {I J H : Type*} [Fintype I] [Fintype J] [Monoid H]

/-- Coordinates i index the variables in one argument and j the arguments. -/
abbrev DigitArray (K I J : Type*) [Fintype K] := I × J → Fin (Fintype.card K)

/-- Joint scalar observation on a list of simultaneous arguments. -/
def joint (c : I → H →* K) (h : H) : (J → I → K) →+ (J → K) where
  toFun z j := ∑ i, c i h * z j i
  map_zero' := by ext; simp
  map_add' z w := by ext; simp [mul_add, sum_add_distrib]

omit [Fintype K] [Fintype J] [CharP K p] hp in
@[simp] theorem joint_apply (c : I → H →* K) (h : H) (z : J → I → K) (j : J) :
    joint c h z j = ∑ i, c i h * z j i := rfl

namespace DigitArray

variable (e : DigitArray K I J) (c : I → H →* K) (τ : H →* K) (k : J → ℕ)

def total : ℕ := ∑ u, (e u).val

def length (p a : ℕ) : ℕ := ∑ u, digitWeight p a (e u).val

def reciprocal (p a : ℕ) : K := ∏ u, (digitFactorial p a (e u).val : K)⁻¹

def value (z : J → I → K) : K := ∏ u, (z u.2 u.1) ^ (e u).val

def row (i : I) : ℕ := ∑ j, (e (i,j)).val

def column (j : J) : ℕ := ∑ i, (e (i,j)).val

/-- Row character and column powers are prescribed separately. -/
def Admissible : Prop :=
  (∀ h, ∏ i, c i h ^ e.row i = τ h) ∧
  (∀ j, ExponentsEq K (e.column j) (k j))

def selected : Finset (DigitArray K I J) :=
  univ.filter fun e : DigitArray K I J => e.Admissible c τ k

def shortest (p a n : ℕ) : Finset (DigitArray K I J) :=
  (selected c τ k).filter fun e => e.length p a = n

/-- Joint character of the row group and the full multiplicative column
monoid, with zero retained in each coordinate. -/
def symbol : H × (J → K) →* K where
  toFun t := ∏ u, (c u.1 t.1 * t.2 u.2) ^ (e u).val
  map_one' := by simp
  map_mul' t v := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Pi.mul_apply, ← prod_mul_distrib]
    exact prod_congr rfl fun u _ => by rw [mul_mul_mul_comm, mul_pow]

def target : H × (J → K) →* K where
  toFun t := τ t.1 * ∏ j, t.2 j ^ k j
  map_one' := by simp
  map_mul' t v := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Pi.mul_apply, mul_pow, prod_mul_distrib]
    rw [mul_mul_mul_comm]

omit [CharP K p] hp

theorem symbol_eval (h : H) (s : J → K) :
    e.symbol c (h,s) = (∏ i, c i h ^ e.row i) * ∏ j, s j ^ e.column j := by
  change ∏ u, (c u.1 h * s u.2) ^ (e u).val = _
  simp only [mul_pow, prod_mul_distrib, Fintype.prod_prod_type, row, column]
  congr 1
  · simp_rw [prod_pow_eq_pow_sum]
  rw [prod_comm]
  simp_rw [prod_pow_eq_pow_sum]

omit [Fintype K] in
private theorem one_coordinate (d : J → ℕ) (j : J) (z : K) :
    ∏ t, (if t = j then z else 1) ^ d t = z ^ d j := by
  rw [prod_eq_single j (fun t _ h => by simp [h]) (by simp)]
  simp

theorem symbol_eq_iff : e.symbol c = target τ k ↔ e.Admissible c τ k := by
  constructor
  · intro h
    constructor
    · intro v
      have hh := DFunLike.congr_fun h (v,1)
      rw [symbol_eval] at hh
      simpa [target] using hh
    intro j z
    have hh := DFunLike.congr_fun h (1, fun t => if t = j then z else 1)
    rw [symbol_eval] at hh
    simpa [target, one_coordinate] using hh
  rintro ⟨hr, hc⟩
  apply DFunLike.ext
  rintro ⟨v, s⟩
  rw [symbol_eval, hr]
  exact congrArg (τ v * ·) (prod_congr rfl fun j _ => hc j (s j))

theorem mem_selected : e ∈ selected c τ k ↔ e.Admissible c τ k := by
  simp [selected]

theorem mem_shortest (p a n : ℕ) :
    e ∈ shortest c τ k p a n ↔ e.Admissible c τ k ∧ e.length p a = n := by
  simp [shortest, mem_selected]

theorem total_character {f : DigitArray K I J}
    (he : e.Admissible c τ k) (hf : f.Admissible c τ k) :
    ExponentsEq K e.total f.total := by
  intro z
  have hs := ((e.symbol_eq_iff c τ k).mpr he).trans ((f.symbol_eq_iff c τ k).mpr hf).symm
  have hv := DFunLike.congr_fun hs (1, fun _ => z)
  simpa [symbol, prod_pow_eq_pow_sum, total] using hv

end DigitArray

end PhasePrices.Witt
