import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Orthogonal row spaces and the denominator of their relative volume

The two block determinant identities also give the signed complementary
minor relation by choosing coordinate rows for the test matrix.
-/

open Matrix
open scoped Matrix

namespace TwoStrips

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Test a pair of orthogonal row systems against arbitrary completing rows. -/
theorem complementary_det
    (H : Matrix ι (ι ⊕ κ) ℝ) (T Y : Matrix κ (ι ⊕ κ) ℝ)
    (horth : H * Tᵀ = 0) :
    (H.fromRows Y).det * (H.fromRows T).det =
      (H * Hᵀ).det * (Y * Tᵀ).det := by
  rw [← det_transpose (H.fromRows T), ← det_mul, transpose_fromRows,
    fromRows_mul_fromCols, horth, det_fromBlocks_zero₁₂]

/-- A common denominator suffices for the determinant once every other row
differs from a multiple of the pivot row by an integral row. -/
theorem integral_completion
    (A : Matrix ι ι ℝ) (p : ι) (D : ℕ) (weight : ι → ℝ)
    (hp : weight p = 0)
    (hfirst : ∀ j, ∃ n : ℤ, (D : ℝ) * A p j = n)
    (hother : ∀ i, i ≠ p → ∀ j, ∃ n : ℤ, A i j - weight i * A p j = n) :
    ∃ n : ℤ, (D : ℝ) * A.det = n := by
  let B : Matrix ι ι ℝ := Matrix.of fun i j => A i j - weight i * A p j
  have hb : ∀ j, B p j = A p j := by simp [B, hp]
  have heq : A.det = B.det := by
    apply det_eq_of_forall_row_eq_smul_add_const weight p hp
    intro i j
    rw [hb, show B i j = A i j - weight i * A p j from rfl]
    ring
  let G := B.updateRow p ((D : ℝ) • B p)
  have hg : ∀ i j, ∃ n : ℤ, G i j = n := by
    intro i j
    by_cases hi : i = p
    · subst i
      simpa [G, updateRow_apply, hb] using hfirst j
    · simpa [G, updateRow_apply, hi, B] using hother i hi j
  choose M hM using hg
  let N : Matrix ι ι ℤ := Matrix.of M
  have hcast : G = (Int.castRingHom ℝ).mapMatrix N := by
    ext i j
    exact hM i j
  refine ⟨N.det, ?_⟩
  calc
    (D : ℝ) * A.det = G.det := by
      rw [heq]
      simp [G, det_updateRow_smul]
    _ = (N.det : ℝ) := by
      rw [hcast, ← RingHom.map_det]
      rfl

/-- Integral completion for geometric congruences among the rows of H.
No rationality assumption on the representatives is needed beyond the
integrality of the scaled pivot and the differences. -/
theorem integral_stack
    (H : Matrix ι (ι ⊕ κ) ℝ) (Y : Matrix κ (ι ⊕ κ) ℤ)
    (p : ι) (D : ℕ) (weight : ι → ℝ)
    (hfirst : ∀ j, ∃ n : ℤ, (D : ℝ) * H p j = n)
    (hother : ∀ i, i ≠ p → ∀ j, ∃ n : ℤ, H i j - weight i * H p j = n) :
    ∃ n : ℤ, (D : ℝ) * (H.fromRows (Y.map (Int.castRingHom ℝ))).det = n := by
  let w : ι ⊕ κ → ℝ := Sum.elim (fun i => if i = p then 0 else weight i) (fun _ => 0)
  refine integral_completion _ (Sum.inl p : ι ⊕ κ) D w (by simp [w]) ?_ ?_
  · simpa only [fromRows_apply_inl] using hfirst
  rintro (i | i) hi j
  · have hip : i ≠ p := fun eq => hi (congrArg Sum.inl eq)
    simpa [w, hip] using hother i hip j
  · exact ⟨Y i j, by simp [w]⟩

/-- A factor with integral multiples on a primitive collection of integers
has integral value. The proof works without dividing by the second real. -/
theorem primitive_integral_ratio (x y : ℝ)
    (h : ∀ p : ℕ, p.Prime → ∃ t n : ℤ, ¬(p : ℤ) ∣ t ∧ x * t = n * y) :
    ∃ n : ℤ, x = n * y := by
  let I : Ideal ℤ := {
    carrier := {t | ∃ n : ℤ, x * (t : ℝ) = n * y}
    zero_mem' := by exact ⟨0, by simp⟩
    add_mem' := by
      rintro u v ⟨j, hj⟩ ⟨k, hk⟩
      refine ⟨j+k, ?_⟩
      rw [Int.cast_add, Int.cast_add, mul_add, hj, hk, add_mul]
    smul_mem' := by
      rintro a t ⟨j, hj⟩
      refine ⟨a*j, ?_⟩
      rw [smul_eq_mul, Int.cast_mul, Int.cast_mul]
      calc
        x * (a * (t : ℝ)) = a * (x * t) := by ring
        _ = _ := by rw [hj]; ring }
  let g := Submodule.IsPrincipal.generator I
  have hdvd : ∀ t : ℤ, t ∈ I → g ∣ t := by
    intro t ht
    apply Ideal.mem_span_singleton.mp
    rwa [show Ideal.span {g} = I from Ideal.span_singleton_generator I]
  have hg : g.natAbs = 1 := by
    by_contra hn
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨t, n, ht, htn⟩ := h p hp
    apply ht
    apply dvd_trans _ (hdvd t ⟨n, htn⟩)
    exact Int.dvd_natAbs.mp (by exact_mod_cast hpg)
  have h1 : (1 : ℤ) ∈ I := by
    rw [← Ideal.span_singleton_generator I]
    apply Ideal.mem_span_singleton.mpr
    change g ∣ 1
    have hgg : g ∣ (g.natAbs : ℤ) := Int.dvd_natAbs.mpr (dvd_refl g)
    simpa [hg] using hgg
  obtain ⟨n, hn⟩ := h1
  exact ⟨n, by simpa using hn⟩

/-- The coefficient system is primitive if modulo each prime some completing
test gives a determinant prime to that prime. Coordinate tests suffice. -/
def PrimitiveRows (T : Matrix κ (ι ⊕ κ) ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ Y : Matrix κ (ι ⊕ κ) ℤ, ¬(p : ℤ) ∣ (Y * Tᵀ).det

/-- The arithmetic half of the Hankel volume estimate. -/
theorem volume_comparison
    (H : Matrix ι (ι ⊕ κ) ℝ) (T : Matrix κ (ι ⊕ κ) ℤ) (D : ℕ)
    (hD : 0 < D)
    (horth : H * (T.map (Int.castRingHom ℝ))ᵀ = 0)
    (hprim : PrimitiveRows T)
    (hden : ∀ Y : Matrix κ (ι ⊕ κ) ℤ, ∃ n : ℤ,
      (D : ℝ) * (H.fromRows (Y.map (Int.castRingHom ℝ))).det = n)
    (hpos : 0 < (H * Hᵀ).det) :
    let B := T.map (Int.castRingHom ℝ)
    (B * Bᵀ).det ≤ (D : ℝ)^2 * (H * Hᵀ).det := by
  let B := T.map (Int.castRingHom ℝ)
  let W := H.fromRows B
  let X := (H * Hᵀ).det
  have hx : 0 < X := hpos
  have hratio : ∃ n : ℤ, D * X = (n : ℝ) * W.det := by
    apply primitive_integral_ratio
    intro p hp
    obtain ⟨Y, hy⟩ := hprim p hp
    obtain ⟨n, hn⟩ := hden Y
    refine ⟨(Y * Tᵀ).det, n, hy, ?_⟩
    have hmap : (((Y * Tᵀ).det : ℤ) : ℝ) =
        (Y.map (Int.castRingHom ℝ) * Bᵀ).det := by
      rw [show Bᵀ = Tᵀ.map (Int.castRingHom ℝ) from rfl, ← Matrix.map_mul]
      exact (Int.castRingHom ℝ).map_det _
    rw [hmap, mul_assoc, ← complementary_det H B _ horth, ← mul_assoc, hn]
  obtain ⟨n, hn⟩ := hratio
  have hne : n ≠ 0 := by
    intro he
    rw [he, Int.cast_zero, zero_mul] at hn
    exact (mul_pos (Nat.cast_pos.mpr hD) hx).ne hn.symm
  have hn1 : 1 ≤ (n : ℝ)^2 := by
    have habs : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    simpa using (one_le_pow₀ habs (n := 2))
  have hw : W.det ^ 2 = X * (B * Bᵀ).det := by
    rw [sq]
    exact complementary_det H B B horth
  change (B * Bᵀ).det ≤ (D : ℝ)^2 * X
  apply le_of_mul_le_mul_left _ hx
  calc
    X * (B * Bᵀ).det = W.det^2 := hw.symm
    _ ≤ (n : ℝ)^2 * W.det^2 := le_mul_of_one_le_left (sq_nonneg _) hn1
    _ = X * ((D : ℝ)^2 * X) := by rw [← mul_pow, ← hn]; ring

end
end TwoStrips
