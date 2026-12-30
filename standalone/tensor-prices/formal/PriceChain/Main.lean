module
public import PriceChain.Invariant

@[expose] public section

/-!
# The two distinguished chains

Index the coordinates by 0,...,n−1. The coefficient of the k-th
power pairing on two standard basis vectors is one exactly when
i+j+1=n+k. The shift sends e_(i+1) to e_i.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

abbrev Vec (K : Type*) (n : ℕ) := Fin n → K

variable {K : Type*} [Field K] {n : ℕ}

def shift (K : Type*) [Field K] (n : ℕ) : Module.End K (Vec K n) where
  toFun x i := if h : i.val + 1 < n then x ⟨i.val+1,h⟩ else 0
  map_add' x y := by funext i; by_cases h : i.val + 1 < n <;> simp [h]
  map_smul' a x := by funext i; by_cases h : i.val + 1 < n <;> simp [h]

def base (K : Type*) [Field K] (n : ℕ) : Series K (Vec K n) :=
  fun k => LinearMap.mk₂ K
    (fun x y : Vec K n => ∑ i, ∑ j, if i.val + j.val + 1 = n + k then x i * y j else 0)
    (fun x y z => by simp [add_mul, ite_add_zero, sum_add_distrib])
    (fun c x y => by simp [mul_sum,mul_ite,mul_assoc])
    (fun x y z => by simp [mul_add, ite_add_zero, sum_add_distrib])
    (fun c x y => by simp [mul_sum,mul_ite,mul_left_comm])

def twist (K : Type*) [Field K] (n : ℕ) : Series K (Vec K n) :=
  fun k => base K n k + base K n (k+1)

lemma base_symm (k : ℕ) : (base K n k).IsSymm := by
  constructor
  intro x y
  simp only [base, LinearMap.mk₂_apply]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    rw [Nat.add_comm i.val j.val, mul_comm]

lemma base_single (k : ℕ) (i : Fin n) (a : K) (x : Vec K n) :
    base K n k x (Pi.single i a) =
      ∑ j, if j.val + i.val + 1 = n + k then x j * a else 0 := by
  simp only [base, LinearMap.mk₂_apply]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem i (mem_univ _), Pi.single_eq_same]
  intro l _ hl
  simp [Pi.single_eq_of_ne hl]

lemma base_test (k : ℕ) (i j : Fin n) (h : i.val + j.val + 1 = n + k)
    (x : Vec K n) : base K n k x (Pi.single j 1) = x i := by
  rw [base_single, sum_eq_single_of_mem i (mem_univ _), ite_eq_left h, mul_one]
  intro l _ hl
  exact ite_eq_right (fun h' => hl (Fin.ext (by omega)))

lemma base_entry (k : ℕ) (i j : Fin n) (a b : K) :
    base K n k (Pi.single i a) (Pi.single j b) =
      if i.val + j.val + 1 = n + k then a * b else 0 := by
  rw [base_single, sum_eq_single_of_mem i (mem_univ _), Pi.single_eq_same]
  intro l _ hl
  simp [Pi.single_eq_of_ne hl]

lemma base_shift (k : ℕ) (x y : Vec K n) :
    base K n k x (shift K n y) = base K n (k+1) x y := by
  simp only [base, LinearMap.mk₂_apply]
  apply sum_congr rfl
  intro i _
  by_cases h : k < i.val
  · let j : Fin n := ⟨n+k-1-i.val,by omega⟩
    let a : Fin n := ⟨j.val+1,by unfold j; dsimp; omega⟩
    have hj : i.val + j.val + 1 = n + k := by unfold j; dsimp; omega
    have ha : i.val + a.val + 1 = n + (k + 1) := by unfold a; dsimp; omega
    rw [sum_eq_single_of_mem j (mem_univ _), sum_eq_single_of_mem a (mem_univ _),
      ite_eq_left hj, ite_eq_left ha]
    · change x i * (if h : j.val + 1 < n then y ⟨_,h⟩ else 0) = _
      rw [dite_eq_left a.isLt]
    · intro l _ hl
      exact ite_eq_right (fun h' => hl (Fin.ext (by omega)))
    · intro l _ hl
      exact ite_eq_right (fun h' => hl (Fin.ext (by omega)))
  exact sum_congr rfl fun j _ => by
    rw [ite_eq_right (show i.val + j.val + 1 ≠ n+(k+1) by omega)]
    split
    · have hz : shift K n y j = 0 := dite_eq_right (by omega)
      rw [hz,mul_zero]
    rfl

lemma shift_base (k : ℕ) (x y : Vec K n) :
    base K n k (shift K n x) y = base K n (k+1) x y := by
  rw [(base_symm _).eq, base_shift, (base_symm _).eq]

lemma twist_eq (k : ℕ) (x y : Vec K n) :
    twist K n k x y = base K n k x (y + shift K n y) := by
  rw [map_add,base_shift]
  rfl

end
end PhasePrices.Chain
