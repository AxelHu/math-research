import PhaseDetection.MDSDetection
import PhaseDetection.MDSParam
import PhaseDetection.Moments

/-!
# Exact strength of the three-row MDS test

For any fixed nonzero polar difference, the original three-row test
has moment ratio 1/q, where q is the field size. No further refinement
or choice of a second permutation is needed.
-/

namespace PhaseDetection.MDS

open Glue Refinement Finset

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {d : ℕ} {j : J} {ψ : AddChar F ℂ}
variable [Fintype F]

/-- Orthogonality gives a single surviving fiber in the product sum. -/
theorem product_sum (hψ : ψ.IsPrimitive) {c : F} (hc : c ≠ 0) :
    (∑ s : F, ∑ t : F, ψ (c * (s*t))) = (Fintype.card F : ℂ) := by
  classical
  rw [Finset.sum_eq_single 0]
  · simp
  · intro s _ hs
    simp_rw [← mul_assoc]
    exact AddChar.sum_eq_zero_of_ne_one (hψ (mul_ne_zero hc hs))
  · simp

variable [Fintype V] [Fintype J]

theorem Full.cardinality (h : Full L d) :
    Fintype.card V = (Fintype.card F)^d := by
  classical
  obtain ⟨S, hs⟩ := h.basis_set
  rw [Fintype.card_congr (Equiv.ofBijective _ (h.project S hs)), Fintype.card_fun,
    Fintype.card_coe, hs]

omit [Fintype J] in
theorem pair_moment {I : Type*} [Fintype I] {π : J → Equiv.Perm I}
    {Q : QuadraticForm F V} {c : F}
    (e : (V × F × F) ≃ {z : Tables I V // Match L π π z.1 z.2})
    (hq : ∀ z, defect Q (e z).val.1 (e z).val.2 = c * (z.2.1 * z.2.2))
    (ψ : AddChar F ℂ) (a : F) :
    moment L Q π π ψ a =
      Fintype.card V * (∑ s : F, ∑ t : F, ψ ((a * c) * (s*t))) /
        (Fintype.card V : ℂ) ^ Fintype.card I := by
  classical
  unfold moment
  congr 1
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [hq, Fintype.sum_prod_type, ← mul_assoc]
  rw [sum_const, card_univ, nsmul_eq_mul]

theorem Frame.moment_eq (P R : Frame L d j) (h : Full L d) (Q : QuadraticForm F V)
    (ψ : AddChar F ℂ) (a : F) :
    moment L Q (P.perm R) (P.perm R) ψ a =
      (∑ s : F, ∑ t : F, ψ ((a * P.delta R Q) * (s*t))) / (Fintype.card V : ℂ)^2 := by
  classical
  have hv : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [pair_moment (P.parametrization R h) (P.parametrization_defect R h Q),
    Fintype.card_fin,
    show (Fintype.card V : ℂ)^3 = Fintype.card V * (Fintype.card V : ℂ)^2 by ring,
    mul_div_mul_left _ _ hv]

theorem Frame.moment_zero (P R : Frame L d j) (h : Full L d) (Q : QuadraticForm F V)
    (ψ : AddChar F ℂ) :
    moment L Q (P.perm R) (P.perm R) ψ 0 =
      (Fintype.card F : ℂ)^2 / (Fintype.card V : ℂ)^2 := by
  rw [P.moment_eq R h]
  simp [sq]

theorem Frame.moment_ratio (P R : Frame L d j) (h : Full L d) (Q : QuadraticForm F V)
    (hψ : ψ.IsPrimitive) (hne : P.delta R Q ≠ 0) :
    moment L Q (P.perm R) (P.perm R) ψ 1 =
      moment L Q (P.perm R) (P.perm R) ψ 0 / Fintype.card F := by
  have hf : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [P.moment_eq R h, one_mul, product_sum hψ hne, P.moment_zero R h, div_right_comm,
    sq (Fintype.card F : ℂ), mul_div_cancel_right₀ _ hf]

/-- Every nonlocal form admits a test with the exact prescribed strength. -/
theorem Full.strong_test (h : Full L d) (hF : ringChar F ≠ 2)
    {Q : QuadraticForm F V} (hq : ¬ Invisible L Q) (hψ : ψ.IsPrimitive) :
    ∃ π : J → Equiv.Perm (Fin 3),
      moment L Q π π ψ 0 =
        (Fintype.card F : ℂ)^2 / ((Fintype.card F : ℂ)^d)^2 ∧
      moment L Q π π ψ 1 = moment L Q π π ψ 0 / Fintype.card F := by
  obtain ⟨_, P, R, hn⟩ := h.separating_frames hF (mt invisible_of_mem_squareSpace hq)
  refine ⟨P.perm R, ?_, P.moment_ratio R h Q hψ (sub_ne_zero.mpr hn)⟩
  rw [P.moment_zero R h, h.cardinality, Nat.cast_pow]

omit [Fintype F] in
/-- All smaller tests agree with the trivial phase, independently of the
choice of the two permutation families. -/
theorem Full.small_moments (h : Full L d) (Q : QuadraticForm F V)
    (ψ : AddChar F ℂ) {k : ℕ} (hk : k ≤ 2) (π τ : J → Equiv.Perm (Fin k)) :
    moment L Q π τ ψ 1 = moment L Q π τ ψ 0 := by
  by_contra ne
  obtain ⟨_, _, hm, hd⟩ := witness_of_moment_ne ne
  exact hd ((h.vanishes_two Q).defect_zero hk hm)

end PhaseDetection.MDS
