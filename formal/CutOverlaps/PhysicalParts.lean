import CutOverlaps.LossTransfer

/-! Reading the remainder inside a shifted physical cell and then
taking another remainder agrees exactly with the single finer read.
All equalities use floors, also at grid boundaries. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Packet
open Transfer

variable {K : Type*} [Fintype K] (θ : K → Fin 3) (t : ℕ)

def withinGrid (z : Space K) :=
  (2:ℝ)^t • (z - Layout.physical θ) - lattice ((Reference.grid θ).cell t z)

theorem piece_mesh (z : Space K) (h : ℕ) :
    mesh (2^h) (withinGrid θ t z) = fun i => (Reference.grid θ).cell (t+h) z i -
      (2:ℤ)^h * (Reference.grid θ).cell t z i := by
  funext i
  rw [withinGrid,lattice_mesh,Layout.shift_label θ (t+h),Natural.label]
  simp only [mesh,Nat.cast_pow,Nat.cast_ofNat,PiLp.smul_apply,smul_eq_mul,
    pow_add,←mul_assoc,mul_comm ((2:ℝ)^h) ((2:ℝ)^t)]

theorem piece_zero (z : Space K) : mesh 1 (withinGrid θ t z) = 0 := by
  simpa only [pow_zero,Nat.add_zero,one_mul,sub_self,Pi.zero_def] using piece_mesh θ t z 0

theorem piece_split (z : Space K) (h : ℕ) :
    (2:ℝ)^h • withinGrid θ t z - lattice (mesh (2^h) (withinGrid θ t z)) = withinGrid θ (t+h) z := by
  rw [piece_mesh]
  ext i
  simp only [withinGrid,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,lattice,
    Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_add]
  ring

theorem piece_same (x y : Space K) (h : ℕ)
    (coarse : (Reference.grid θ).cell t y = (Reference.grid θ).cell t x) :
    mesh (2^h) (withinGrid θ t y) = mesh (2^h) (withinGrid θ t x) ↔
      (Reference.grid θ).cell (t+h) y = (Reference.grid θ).cell (t+h) x := by
  rw [piece_mesh,piece_mesh,coarse]
  simp only [funext_iff,sub_left_inj]

theorem piece_size (z : Space K) (k : ℕ) :
    Tariff.size ((Natural.grid K).cell k (withinGrid θ t z)) ≤ Tariff.dim K * 2^k := by
  have e : (Natural.grid K).cell k (withinGrid θ t z) = mesh (2^k) (withinGrid θ t z) := by
    funext i
    rw [Natural.label,mesh,Nat.cast_pow,Nat.cast_ofNat]
  rw [e,piece_mesh]
  simpa only [Nat.add_sub_cancel_left] using
    Tariff.digit_size θ z (Nat.le_add_right t k) (show t+k ≤ t+k from le_rfl)

end CutOverlaps.Dictionary.Packet
