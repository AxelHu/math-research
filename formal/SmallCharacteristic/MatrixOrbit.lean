import SmallCharacteristic.Interpolation
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
/-!
The matrix orbit in Lemma 6.2. Use coordinates diagonalizing one
nonidentity projective transformation. The two off-diagonal witnesses
assert that neither eigenline is fixed by the whole group.
-/

namespace SmallCharacteristic.MatrixOrbit

open Submodule Module Matrix

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

variable {K ι : Type*} [Field K]

theorem span_closed {P : ι → Mat K}
    (mult : ∀ i j, ∃ k, ∃ c : K, P i * P j = c • P k)
    {A B : Mat K} (ha : A ∈ span K (Set.range P)) (hb : B ∈ span K (Set.range P)) :
    A * B ∈ span K (Set.range P) := by
  let S := span K (Set.range P)
  refine span_induction₂ (p := fun a b _ _ => a * b ∈ S) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨k, c, hk⟩ := mult i j
    rw [hk]
    exact S.smul_mem c (subset_span (Set.mem_range_self k))
  · intro y _
    rw [zero_mul]
    exact S.zero_mem
  · intro x _
    rw [mul_zero]
    exact S.zero_mem
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact S.add_mem hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact S.add_mem hy hz
  · intro r x y _ _ h
    rw [smul_mul_assoc]
    exact S.smul_mem r h
  · intro r x y _ _ h
    rw [mul_smul_comm]
    exact S.smul_mem r h

/-- Recover the full algebra of matrices by multiplying by the two
diagonal idempotents. -/
theorem span_full {P : ι → Mat K}
    (mult : ∀ i j, ∃ k, ∃ c : K, P i * P j = c • P k)
    (unit : (1 : Mat K) ∈ span K (Set.range P))
    (diag : ∃ i, P i 0 1 = 0 ∧ P i 1 0 = 0 ∧ P i 0 0 ≠ P i 1 1)
    (upper : ∃ i, P i 0 1 ≠ 0)
    (lower : ∃ i, P i 1 0 ≠ 0) :
    span K (Set.range P) = ⊤ := by
  let S := span K (Set.range P)
  have member (i : ι) : P i ∈ S := subset_span (Set.mem_range_self i)
  obtain ⟨a, h₁, h₂, h₃⟩ := diag
  have h00 : single 0 0 (1 : K) ∈ S := by
    apply (S.smul_mem_iff (sub_ne_zero.mpr h₃)).mp
    have eq : (P a 0 0 - P a 1 1) • (single 0 0 1 : Mat K) =
        P a - (P a 1 1) • (1 : Mat K) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [h₁, h₂]
    rw [eq]
    exact S.sub_mem (member a) (S.smul_mem _ unit)
  have h11 : single 1 1 (1 : K) ∈ S := by
    have eq : (single 1 1 1 : Mat K) = 1 - single 0 0 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [eq]
    exact S.sub_mem unit h00
  have witnesses (i j : Fin 2) : ∃ X ∈ S, X i j ≠ 0 := by
    obtain ⟨b, hb⟩ := upper
    obtain ⟨c, hc⟩ := lower
    fin_cases i <;> fin_cases j
    · exact ⟨1, unit, by simp⟩
    · exact ⟨P b, member b, hb⟩
    · exact ⟨P c, member c, hc⟩
    · exact ⟨1, unit, by simp⟩
  have hd (i : Fin 2) : single i i (1 : K) ∈ S := by
    fin_cases i
    · exact h00
    · exact h11
  apply eq_top_iff.mpr
  intro X _
  refine Matrix.induction_on' (P := fun x => x ∈ S) X S.zero_mem
    (fun _ _ h k => S.add_mem h k) ?_
  intro i j x
  obtain ⟨A, ha, hn⟩ := witnesses i j
  have hu := span_closed mult (span_closed mult (hd i) ha) (hd j)
  rw [single_mul_mul_single, one_mul, mul_one] at hu
  have hv := S.smul_mem (x / A i j) hu
  simpa [smul_single, div_mul_cancel₀ _ hn] using hv

/-- Finite-fiber core of Lemma 6.2, with the coordinate system on matrices
allowed to vary by any invertible linear map. The geometric trace step
provides the displayed monomial moments in the paper. -/
theorem orbit_trace [Fintype ι] {P : ι → Mat K} {π : ℕ}
    (hπ : 3 ≤ π) (hc : Fintype.card ι = π + 1)
    (mult : ∀ i j, ∃ k, ∃ c : K, P i * P j = c • P k)
    (unit : (1 : Mat K) ∈ span K (Set.range P))
    (diag : ∃ i, P i 0 1 = 0 ∧ P i 1 0 = 0 ∧ P i 0 0 ≠ P i 1 1)
    (upper : ∃ i, P i 0 1 ≠ 0)
    (lower : ∃ i, P i 1 0 ≠ 0)
    (hnz : ∀ i, P i ≠ 0)
    (hdist : ∀ i j, i ≠ j → P i ∉ K ∙ P j)
    (E : Mat K ≃ₗ[K] Mat K)
    {τ : Type*} [Fintype τ] (B : Basis τ K (Mat K)) (w : ι → K)
    (moments : ∀ j : Fin (π - 2) → τ,
      ∑ i, w i * ∏ a, B.coord (j a) (E (P i)) = 0) : w = 0 := by
  have hspan : span K (Set.range (E ∘ P)) = ⊤ := by
    rw [Set.range_comp]
    change span K (E.toLinearMap '' Set.range P) = ⊤
    rw [← map_span, span_full mult unit diag upper lower, Submodule.map_top, E.range]
  refine Interpolation.trace_vanish B w hspan ?_ ?_ ?_
  · intro i
    exact fun hz => hnz i (E.map_eq_zero_iff.mp hz)
  · intro i j hne hi
    apply hdist i j hne
    obtain ⟨c, h⟩ := mem_span_singleton.mp hi
    exact mem_span_singleton.mpr ⟨c, E.injective (by rw [map_smul]; exact h)⟩
  · have hdeg : Fintype.card ι - finrank K (Mat K) + 1 = π - 2 := by
      simp only [Mat, finrank_matrix, Fintype.card_fin, Module.finrank_self, hc]
      omega
    rw [hdeg]
    exact moments

end SmallCharacteristic.MatrixOrbit
