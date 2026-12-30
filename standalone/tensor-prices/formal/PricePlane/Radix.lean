module

public import PricePlane.Compression

/-!
# Progression-free control codes

Digits bounded by b are written in base 2b. A common squared norm
forces every arithmetic progression to be constant, by equality in the
coordinatewise convexity inequality for the square function.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

namespace Radix

variable {k b : ℕ}

def pack (b : ℕ) (x : Fin k → ℕ) := ∑ i, x i * b ^ i.val

theorem zero (x : Fin 0 → ℕ) : pack b x = 0 := by simp [pack]

theorem step (x : Fin (k+1) → ℕ) :
    pack b x = x 0 + b * pack b (fun i : Fin k => x i.succ) := by
  rw [pack,Fin.sum_univ_succ,pack,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lt (x : Fin k → ℕ) (hx : ∀ i, x i < b) : pack b x < b^k := by
  induction k with
  | zero => simp [zero]
  | succ k ih =>
    rw [step,pow_succ',← Nat.add_one_le_iff]
    have h := Nat.mul_le_mul_left b
      (Nat.succ_le_of_lt (ih (fun i => x i.succ) (fun i => hx i.succ)))
    rw [Nat.mul_succ] at h
    exact le_trans (by have := hx 0; omega) h

theorem inject {x y : Fin k → ℕ} (hx : ∀ i, x i < b) (hy : ∀ i, y i < b)
    (h : pack b x = pack b y) : x = y := by
  induction k with
  | zero => exact funext fun i => i.elim0
  | succ k ih =>
    rw [step,step] at h
    have h0 := congrArg (· % b) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hx 0),Nat.mod_eq_of_lt (hy 0)] at h0
    rw [h0] at h
    have hs := ih (x := fun i => x i.succ) (y := fun i => y i.succ)
      (fun i => hx i.succ) (fun i => hy i.succ)
      (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (hx 0)) (Nat.add_left_cancel h))
    exact funext fun i => Fin.cases h0 (fun j => congrFun hs j) i

theorem add (b : ℕ) (x y : Fin k → ℕ) :
    pack b (fun i => x i + y i) = pack b x + pack b y := by
  simp [pack,add_mul,Finset.sum_add_distrib]

def norm (x : Fin k → Fin b) : Fin (k*b^2+1) :=
  ⟨∑ i, (x i).val^2, Nat.lt_succ_of_le (by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (x i).val^2) (b^2)
      (fun i _ => Nat.pow_le_pow_left (x i).isLt.le _))⟩

private theorem square {x y z : ℕ} (h : x+z = y+y) :
    y^2 + y^2 ≤ x^2 + z^2 ∧ (y^2 + y^2 = x^2 + z^2 → x = z) := by
  have h' : (x : ℤ) + z = y + (y : ℤ) := by exact_mod_cast h
  have h₁ := congrArg (fun a : ℤ => a^2) h'
  constructor
  · have h₂ : (y : ℤ)^2 + y^2 ≤ (x : ℤ)^2 + (z : ℤ)^2 := by
      nlinarith [sq_nonneg ((x : ℤ)-z)]
    exact_mod_cast h₂
  · intro he
    have h₂ : (y : ℤ)^2 + y^2 = (x : ℤ)^2 + (z : ℤ)^2 := by exact_mod_cast he
    have hz : ((x : ℤ)-z)^2 = 0 := by nlinarith
    exact_mod_cast (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))

theorem sphere {x y z : Fin k → Fin b} (hx : norm x = norm y) (hz : norm z = norm y)
    (h : pack (2*b) (fun i => (x i).val) + pack (2*b) (fun i => (z i).val) =
      pack (2*b) (fun i => (y i).val) + pack (2*b) (fun i => (y i).val)) :
    x = z := by
  rw [← add,← add] at h
  have hv := inject (fun i => by have := (x i).isLt; have := (z i).isLt; omega)
    (fun i => by have := (y i).isLt; omega) h
  have h0 := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => (square (congrFun hv i)).1)
  have he : ∀ i, (y i).val^2 + (y i).val^2 = (x i).val^2 + (z i).val^2 := by
    simp only [Finset.sum_add_distrib,Finset.mem_univ,forall_const] at h0
    exact h0.mp (by rw [show ∑ i, (x i).val^2 = ∑ i, (y i).val^2 from
      congrArg Fin.val hx,show ∑ i, (z i).val^2 = ∑ i, (y i).val^2 from congrArg Fin.val hz])
  exact funext fun i => Fin.ext ((square (congrFun hv i)).2 (he i))

end Radix
end PhasePrices.Plane
