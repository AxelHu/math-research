import CutOverlaps.PacketAveraging

/-! Rescale the current variable inside each realised coarse cell.
Its mean fine entropy is exactly the original entropy increment. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Cells Transfer
variable {K F : Type*} [Fintype K] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P] (X : F → Space K)

def lattice (z : K → ℤ) : Space K := WithLp.toLp 2 (fun j => (z j:ℝ))

theorem lattice_mesh (M : ℕ) (z : K → ℤ) (x : Space K) (j : K) :
    mesh M (x - lattice z) j = mesh M x j - (M:ℤ)*z j := by
  change ⌊(M:ℝ)*(x j - (z j:ℝ))⌋ = ⌊(M:ℝ)*x j⌋ - (M:ℤ)*z j
  rw [mul_sub,←Int.floor_sub_intCast]
  push_cast
  rfl

theorem lattice_shift (n : ℕ) (z : K → ℤ) : H P n (fun x => X x - lattice z) = H P n X := by
  have h : observation n (fun x => X x - lattice z) = observation n X := by
    apply Cells.ext
    intro x
    ext y
    change (mesh (2^n) (X y-lattice z) = mesh (2^n) (X x-lattice z)) ↔
      mesh (2^n) (X y) = mesh (2^n) (X x)
    simp only [funext_iff,lattice_mesh,sub_left_inj]
  rw [read_price,read_price,h]

def current (u : ℕ) (x : F) := localValue P (observation u X) x

def currentCell (u : ℕ) (x : F) (j : Fin (current P X u x).size) :=
  (2:ℝ)^u • X ((current P X u x).value j) - lattice (mesh (2^u) (X x))

theorem current_inside {u : ℕ} {x : F} (live : 0 < P.real ((observation u X).atPoint x))
    (j : Fin (current P X u x).size) : mesh 1 (currentCell P X u x j) = 0 := by
  have h : mesh (2^u) (X ((current P X u x).value j)) = mesh (2^u) (X x) :=
    Kernel.supported P _ live j
  funext l
  rw [currentCell,lattice_mesh,←h]
  simp only [mesh,Nat.cast_one,one_mul,PiLp.smul_apply,smul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,sub_self,Pi.zero_apply]

def currentH (u k : ℕ) (x : F) :=
  H (current P X u x).mass k (currentCell P X u x)

theorem current_price (u k : ℕ) (x : F) :
    currentH P X u k x = localH P (observation u X) X (u+k) x := by
  unfold currentH currentCell localH
  rw [lattice_shift,rescale]
  rfl

theorem mean_current (u k : ℕ) :
    (∫ x, currentH P X u k x ∂P) = increment P u k X := by
  simp_rw [current_price]
  rw [mean_localH,increment_eq]

end CutOverlaps.Dictionary.Packet
