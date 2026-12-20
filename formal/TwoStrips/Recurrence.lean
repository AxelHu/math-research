import TwoStrips.Complements
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A finite recurrence as a pair of orthogonal row systems

Use `r` Hankel rows and `k` shifted copies of a coefficient vector of
length `r+1`. The column index is a disjoint sum to allow the two row
systems to be stacked without a choice of orientation.
-/

open Matrix
open scoped Matrix

namespace TwoStrips
noncomputable section

variable {r k : ℕ}

/-- A primitive coefficient vector need not have a unit at either endpoint. -/
def PrimitiveCoeffs (r : ℕ) (c : ℕ → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ j : ℕ, j ≤ r ∧ ¬(p : ℤ) ∣ c j

/-- Integer shifts, truncated to degree r. -/
def shifts (r k : ℕ) (c : ℕ → ℤ) : Matrix (Fin k) (Fin r ⊕ Fin k) ℤ :=
  Matrix.of fun i j =>
    let n := (finSumFinEquiv j).val
    if i.val ≤ n ∧ n ≤ i.val + r then c (n - i.val) else 0

/-- Consecutive windows of a sequence. -/
def hankel (r k : ℕ) (x : ℕ → ℝ) : Matrix (Fin r) (Fin r ⊕ Fin k) ℝ :=
  Matrix.of fun i j => x (i.val + (finSumFinEquiv j).val)

/-- At each prime, start the selected columns at the first surviving coefficient.
The resulting triangular matrix has nonzero diagonal modulo the prime. -/
theorem shifts_primitive {c : ℕ → ℤ} (hc : PrimitiveCoeffs r c) :
    PrimitiveRows (shifts r k c) := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  let q := Nat.find (hc p hp)
  have hq : q ≤ r ∧ ¬(p : ℤ) ∣ c q := Nat.find_spec (hc p hp)
  let f : Fin k → Fin r ⊕ Fin k := fun i =>
    finSumFinEquiv.symm ⟨q + i.val, by omega⟩
  let Y : Matrix (Fin k) (Fin r ⊕ Fin k) ℤ :=
    Matrix.of fun i j => if j = f i then 1 else 0
  let A := Y * (shifts r k c)ᵀ
  have ha (i j : Fin k) :
      A i j = if j.val ≤ q + i.val ∧ q + i.val ≤ j.val + r then c (q+i.val-j.val) else 0 := by
    have hsel : A i j = shifts r k c j (f i) := by
      simp [A, Y, mul_apply, Matrix.of_apply, ite_mul]
    rw [hsel]
    simp [shifts, f]
  let B := A.map (Int.castRingHom (ZMod p))
  have hl : B.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    change (A i j : ZMod p) = 0
    rw [ha]
    split
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      by_contra hd
      have hsmall : q + i.val - j.val < q := by omega
      exact Nat.find_min (hc p hp) hsmall ⟨by omega, hd⟩
    · simp
  have hdet : B.det ≠ 0 := by
    rw [det_of_lowerTriangular B hl, Finset.prod_ne_zero_iff]
    intro i _
    change (A i i : ZMod p) ≠ 0
    rw [ha, if_pos (by omega), Nat.add_sub_cancel, ne_eq,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hq.2
  refine ⟨Y, ?_⟩
  intro hd
  apply hdet
  change ((Int.castRingHom (ZMod p)).mapMatrix A).det = 0
  rw [← RingHom.map_det]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd

/-- The degree-r recurrence on precisely the required finite range. -/
def Recurs (r k : ℕ) (x : ℕ → ℝ) (c : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, n + 1 < r + k →
    (∑ u ∈ Finset.range (r+1), x (n+u) * (c u : ℝ)) = 0

theorem recurrence_orthogonal {x : ℕ → ℝ} {c : ℕ → ℤ}
    (hrec : Recurs r k x c) :
    hankel r k x * ((shifts r k c).map (Int.castRingHom ℝ))ᵀ = 0 := by
  ext i j
  let F : ℕ → ℝ := fun n =>
    x (i.val+n) * ((if j.val ≤ n ∧ n ≤ j.val+r then c (n-j.val) else 0 : ℤ) : ℝ)
  rw [mul_apply, zero_apply]
  change (∑ u : Fin r ⊕ Fin k, F (finSumFinEquiv u).val) = 0
  rw [Equiv.sum_comp finSumFinEquiv (fun n => F n.val), Fin.sum_univ_eq_sum_range]
  have hs : Finset.Ico j.val (j.val+r+1) ⊆ Finset.range (r+k) := by
    intro n hn
    simp only [Finset.mem_Ico, Finset.mem_range] at *
    omega
  have hz : ∀ n ∈ Finset.range (r+k), n ∉ Finset.Ico j.val (j.val+r+1) → F n = 0 := by
    intro n _ hn
    rw [Finset.mem_Ico] at hn
    have hnot : ¬(j.val ≤ n ∧ n ≤ j.val+r) := by omega
    simp [F, hnot]
  rw [← Finset.sum_subset hs hz, Finset.sum_Ico_eq_sum_range,
    show j.val+r+1-j.val = r+1 by omega]
  refine (Finset.sum_congr rfl ?_).trans (hrec (i.val+j.val) (by omega))
  intro u hu
  rw [Finset.mem_range] at hu
  dsimp [F]
  rw [if_pos (by omega), Nat.add_sub_cancel_left, Nat.add_assoc]

/-- Geometric congruences on an interval. -/
def GeometricModOne (L : ℕ) (x : ℕ → ℝ) (m : ℤ) : Prop :=
  ∀ j : ℕ, j < L → ∃ n : ℤ, x j - (m : ℝ)^j * x 0 = n

theorem hankel_integral_completion {x : ℕ → ℝ} {m : ℤ} {D : ℕ}
    (hr : 0 < r) (hx : GeometricModOne (r+r+k-1) x m)
    (hd : ∃ n : ℤ, (D : ℝ) * x 0 = n)
    (Y : Matrix (Fin k) (Fin r ⊕ Fin k) ℤ) :
    ∃ n : ℤ, (D : ℝ) * ((hankel r k x).fromRows (Y.map (Int.castRingHom ℝ))).det = n := by
  apply integral_stack _ Y ⟨0, hr⟩ D (fun i => (m : ℝ)^i.val)
  · intro j
    obtain ⟨n, hn⟩ := hd
    let l := (finSumFinEquiv j).val
    obtain ⟨a, ha⟩ := hx l (by have := (finSumFinEquiv j).isLt; omega)
    refine ⟨(D : ℤ)*a + m^l*n, ?_⟩
    change (D : ℝ) * x (0+l) = _
    push_cast
    rw [zero_add, ← ha, ← hn]
    ring
  · intro i _ j
    let l := (finSumFinEquiv j).val
    have hl := (finSumFinEquiv j).isLt
    obtain ⟨a, ha⟩ := hx l (by omega)
    obtain ⟨b, hb⟩ := hx (i.val+l) (by omega)
    refine ⟨b - m^i.val*a, ?_⟩
    change x (i.val+l) - (m : ℝ)^i.val * x (0+l) = _
    push_cast
    rw [zero_add, ← ha, ← hb, pow_add]
    ring

theorem recurrence_volume {x : ℕ → ℝ} {m : ℤ} {D : ℕ} {c : ℕ → ℤ}
    (hr : 0 < r) (hD : 0 < D)
    (hx : GeometricModOne (r+r+k-1) x m)
    (hd : ∃ n : ℤ, (D : ℝ) * x 0 = n)
    (hc : PrimitiveCoeffs r c) (hrec : Recurs r k x c)
    (hpos : 0 < (hankel r k x * (hankel r k x)ᵀ).det) :
    let T := (shifts r k c).map (Int.castRingHom ℝ)
    (T * Tᵀ).det ≤ (D : ℝ)^2 * (hankel r k x * (hankel r k x)ᵀ).det :=
  volume_comparison _ _ D hD (recurrence_orthogonal hrec) (shifts_primitive hc)
    (hankel_integral_completion hr hx hd) hpos

end
end TwoStrips
