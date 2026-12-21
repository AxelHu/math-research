import CutOverlaps.PacketScale

/-! Passing from dyadic scales to a logarithmic gain and paying the
diameter-of-a-cube price for a change of orthonormal frame. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer MeasureTheory Cells
variable {K I : Type*} [Fintype K] [Fintype I]

def logSide (d : ℕ) := Real.log d / (2*Real.log 2)

theorem lower_span {r : ℝ} (hr : 0 ≤ r) {d : ℕ} (ht : 1 ≤ (d:ℝ)*r) (k : ℕ) :
    (k:ℝ) - logSide d ≤ span (2^k) (Real.sqrt r) := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => by norm_num [e] at ht
  let M := (2:ℝ)^k
  have hM : 0 < M := by unfold M; positivity
  have bound : M^2 ≤ (d:ℝ)*(1+M*Real.sqrt r)^2 := by
    calc
      _ ≤ (d:ℝ)*((M*Real.sqrt r)^2) := by
        rw [mul_pow,Real.sq_sqrt hr]
        linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg M)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by positivity) (le_add_of_nonneg_left zero_le_one) _) (Nat.cast_nonneg _)
  have h := Real.log_le_log (by positivity) bound
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold logSide span
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have := log_two_pos
  field_simp
  dsimp only [M] at h
  linarith

def widthCost (d : ℕ) := bits (1 / (((2*⌈Real.sqrt d⌉₊+1)^d : ℕ):ℝ))

variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
variable (P : Measure F) [IsProbabilityMeasure P]

def H (k : ℕ) (C : F → Space K) :=
  price P (fun x => (Natural.grid K).cell k (C x))

theorem as_mesh (k : ℕ) (C : F → Space K) :
    H P k C = price P (fun x => mesh (2^k) (C x)) := by
  unfold H
  congr 1
  funext x j
  rw [Natural.label,mesh,Nat.cast_pow,Nat.cast_ofNat]

theorem change_frame (k : ℕ) (C : F → Space K) (U : Space K ≃ₗᵢ[ℝ] Space I) :
    H P k (fun x => U (C x)) ≤ H P k C + widthCost (Fintype.card K) := by
  let w := ⌈extent K⌉₊
  let Z := Natural.cells (fun _ : F => k) C
  have close (x y : F) (h : y ∈ Z.atPoint x) :
      (2:ℝ)^k * dist (U (C x)) (U (C y)) ≤ (w:ℝ) := by
    rw [U.isometry.dist_eq]
    have e : (Natural.grid K).cell k (C y) = (Natural.grid K).cell k (C x) := h
    exact ((Natural.grid K).small k (C x) (C y) e.symm).trans (Nat.le_ceil _)
  have b := Natural.bound (fun _ => k) (fun x => U (C x)) P
    (Z := Z) (fun _ _ _ => rfl) close
  rw [Natural.fee,Natural.options,same_dim U] at b
  exact (Shared.joint P _ Z).trans (add_le_add le_rfl b)

end CutOverlaps.Dictionary.Packet
