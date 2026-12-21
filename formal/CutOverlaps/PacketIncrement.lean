import CutOverlaps.PacketGain

/-! An entropy increment is the conditional entropy of the finer
reading, and rescaling to its starting level is exact. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer MeasureTheory Cells
variable {K F : Type*} [Fintype K] [MeasurableSpace F] [MeasurableSingletonClass F]
variable [Fintype F] (P : Measure F) [IsProbabilityMeasure P]

def increment (u k : ℕ) (X : F → Space K) := H P (u+k) X - H P u X

def observation (k : ℕ) (X : F → Space K) :=
  label (fun x => mesh (2^k) (X x))

theorem read_price (k : ℕ) (X : F → Space K) :
    H P k X = entropy P Set.univ (observation k X) (blank F) := as_mesh P k X

theorem refine_observation (u k : ℕ) (X : F → Space K) :
    (observation (u+k) X).refines (observation u X) := by
  intro x y eq
  have same (a : F) (l : K) (n : ℕ) :
      mesh (2^n) (X a) l = (Natural.grid K).cell n (X a) l := by
    rw [Natural.label,mesh,Nat.cast_pow,Nat.cast_ofNat]
  have key (a : F) (n : ℕ) : mesh (2^n) (X a) = (Natural.grid K).cell n (X a) :=
    funext fun l => same a l n
  change mesh (2^(u+k)) (X y) = mesh (2^(u+k)) (X x) at eq
  change mesh (2^u) (X y) = mesh (2^u) (X x)
  rw [key,key] at eq ⊢
  induction k with
  | zero => exact eq
  | succ k ih => exact ih ((Natural.grid K).finer (u+k) _ _ eq)

theorem increment_eq (u k : ℕ) (X : F → Space K) :
    increment P u k X =
      entropy P Set.univ (observation (u+k) X) (observation u X) := by
  have h := balance P Set.univ (observation (u+k) X) (blank F) (observation u X)
  rw [pair_unit,pair_unit,Shared.known P (refine_observation u k X)] at h
  rw [increment,read_price,read_price]
  linarith only [h]

theorem rescale (u k : ℕ) (X : F → Space K) :
    H P (u+k) X = H P k (fun x => (2:ℝ)^u • X x) := by
  rw [as_mesh,as_mesh]
  congr 1
  funext x i
  simp only [mesh,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,PiLp.smul_apply,smul_eq_mul]
  rw [mul_comm ((2:ℝ)^u),mul_assoc]

theorem increment_scale (u k : ℕ) (X : F → Space K) :
    increment P u k X = increment P 0 k (fun x => (2:ℝ)^u • X x) := by
  rw [increment,increment,zero_add,rescale]
  exact congrArg (_ - ·) (by simpa using rescale P u 0 X)

end CutOverlaps.Dictionary.Packet
