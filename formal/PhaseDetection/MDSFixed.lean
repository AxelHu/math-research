import PhaseDetection.MDSTestBasis
import PhaseDetection.MDSStrength
import PhaseDetection.MDSProbe
import PhaseDetection.Rank
import PhaseDetection.GlueMoments

/-!
# Uniform three-row tests with a fixed anchor

The list is independent of the quadratic form and the character.
Unrefined moments reveal the zero pattern of the selected coordinates.
Changing only the anchor's second permutation also reveals the
quadratic character of each coordinate.
-/

namespace PhaseDetection.MDS.Frame

open Glue Refinement

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype J]
variable {L : J → V →ₗ[F] F} {d : ℕ} {j : J}

/-- Jointly faithful scalar responses require at least the dimension
of the quotient. This does not assert a lower bound for arbitrary,
higher-rank permutation moments. -/
theorem test_count_le {I : Type*} [Fintype I] (P : Frame L d j) (h : Full L d)
    (hF : ringChar F ≠ 2) (tests : I → Frame L d j)
    (sep : ∀ Q : QuadraticForm F V, (∀ i, P.delta (tests i) Q = 0) → Q ∈ squareSpace L) :
    (d-1).choose 2 ≤ Fintype.card I := by
  let g := LinearMap.pi (fun i => P.measure (tests i))
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro z hz
    obtain ⟨Q, rfl⟩ := (squareSpace L).mkQ_surjective z
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply sep
    intro i
    rw [← P.measure_apply]
    exact congrFun hz i
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [h.finrank_hidden_quotient hF, Module.finrank_pi] at le
  exact le

/-- Coordinates given by defect evaluations on chosen exchanges. -/
theorem coordinates (P : Frame L d j) (h : Full L d) (hF : ringChar F ≠ 2) :
    ∃ (tests : Fin ((d-1).choose 2) → Frame L d j)
      (e : (QuadraticForm F V ⧸ squareSpace L) ≃ₗ[F] (Fin ((d-1).choose 2) → F)),
      (∀ i, P.Exchange (tests i)) ∧
      ∀ (Q : QuadraticForm F V) i, e ((squareSpace L).mkQ Q) i = P.delta (tests i) Q := by
  obtain ⟨_, _, ⟨b⟩⟩ := h.quadratic_coordinates hF
  haveI : Module.Finite F (QuadraticForm F V) :=
    Module.Finite.of_injective b.toLinearMap b.injective
  obtain ⟨tests, _, hex, sep⟩ := P.test_basis h hF
  let g := LinearMap.pi (fun i => P.measure (tests i))
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro z hz
    obtain ⟨Q, rfl⟩ := (squareSpace L).mkQ_surjective z
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (sep Q).mpr
    intro i
    rw [← P.measure_apply]
    exact congrFun hz i
  have dim : Module.finrank F (QuadraticForm F V ⧸ squareSpace L) =
      Module.finrank F (Fin ((d-1).choose 2) → F) := by
    rw [h.finrank_hidden_quotient hF, Module.finrank_pi, Fintype.card_fin]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  exact ⟨tests, LinearEquiv.ofBijective g ⟨inj, surj⟩, hex, fun Q i => P.measure_apply _ Q⟩

variable [Fintype F] [Fintype V] {ψ : AddChar F ℂ}

theorem moment_zero_iff (P R : Frame L d j) (h : Full L d) (hF : ringChar F ≠ 2)
    (Q : QuadraticForm F V) (hψ : ψ.IsPrimitive) :
    moment L Q (P.perm R) (P.perm R) ψ 1 = moment L Q (P.perm R) (P.perm R) ψ 0 ↔
      P.delta R Q = 0 := by
  constructor
  · intro eq
    have hd := (moment_eq_unphased_iff L Q _ _ hF hψ).mp eq _ _ (P.matched R 1 1)
    rw [P.response, one_mul, mul_one] at hd
    exact hd
  · intro zero
    rw [P.moment_eq R h, P.moment_eq R h, zero, mul_zero, mul_zero]

/-- On the same first permutation, the locked moment detects the exact
quadratic character of the response, including the zero class. -/
theorem locked_iff [DecidableEq F] (P R : Frame L d j) (h : Full L d)
    (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive) (Q T : QuadraticForm F V) :
    moment L Q (P.perm R) (P.lock R) ψ 1 = moment L T (P.perm R) (P.lock R) ψ 1 ↔
      quadraticChar F (P.delta R Q) = quadraticChar F (P.delta R T) :=
  (P.probe R h).moment_iff hF hψ Q T

/-- A simultaneous zero-detection list of optimal size among exchange
coordinates. Every nontrivial result has ratio exactly 1/|F|. -/
theorem uniform_tests (P : Frame L d j) (h : Full L d) (hF : ringChar F ≠ 2) :
    ∃ π : Fin ((d-1).choose 2) → J → Equiv.Perm (Fin 3),
      ∀ (Q : QuadraticForm F V) (χ : AddChar F ℂ), χ.IsPrimitive →
        (Q ∈ squareSpace L ↔ ∀ i, moment L Q (π i) (π i) χ 1 =
          moment L Q (π i) (π i) χ 0) ∧
        ∀ i, moment L Q (π i) (π i) χ 0 =
          (Fintype.card F : ℂ)^2 / (Fintype.card V : ℂ)^2 ∧
          (moment L Q (π i) (π i) χ 1 ≠ moment L Q (π i) (π i) χ 0 →
            moment L Q (π i) (π i) χ 1 = moment L Q (π i) (π i) χ 0 / Fintype.card F) := by
  obtain ⟨tests, _, _, sep⟩ := P.test_basis h hF
  refine ⟨fun i => P.perm (tests i), fun Q χ hχ => ⟨?_, fun i => ⟨P.moment_zero _ h Q χ,
    fun ne => ?_⟩⟩⟩
  · rw [sep]
    exact forall_congr' fun i => (P.moment_zero_iff (tests i) h hF Q hχ).symm
  · exact P.moment_ratio (tests i) h Q hχ (mt (P.moment_zero_iff _ h hF Q hχ).mpr ne)

end PhaseDetection.MDS.Frame
