module

public import PricePlane.Program

/-!
# Exact controlled programming

The middle operation is independent of the matrix to be programmed.
Its squared norm is at most d². For a unitary matrix the decoding map
has squared norm at most d and the encoding is isometric. The output
identities hold on all register-valued inputs, including inputs indexed
by any external reference or a second half of an EPR pair.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Matrix

theorem square_sum_bound {E J : Type*} [NormedAddCommGroup E] [Fintype J] (v : J → E) :
    ‖∑ j, v j‖ ^ 2 ≤ Fintype.card J * ∑ j, ‖v j‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ v) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : J => (1 : ℝ)) (fun j => ‖v j‖)

variable {I J : Type*} [LinearOrder I] [Fintype I] [Fintype J]

/-- Index all entries by a single ordered alphabet. -/
def coeff (e : J × J ≃ I) (U : Matrix J J ℂ) (i : I) : ℂ :=
  U (e.symm i).1 (e.symm i).2

omit [LinearOrder I] in
theorem unitary_energy [DecidableEq J] (e : J × J ≃ I) (U : Matrix J J ℂ) (hu : Uᴴ * U = 1) :
    energy (coeff e U) = Fintype.card J := by
  have col (j : J) : ∑ i, ‖U i j‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    have h := congrArg (fun M : Matrix J J ℂ => M j j) hu
    rw [Matrix.mul_apply,Matrix.one_apply,ite_eq_left rfl] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.conjTranspose_apply,mul_comm,← starRingEnd_apply,Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [energy,← Equiv.sum_comp e,Fintype.sum_prod_type,Finset.sum_comm]
  simp [coeff,col]

def middle (e : J × J ≃ I) (v : J → Space I) (i : J) : Space I :=
  ∑ j, act (create (e (i,j))) (v j)

theorem middle_bound (e : J × J ≃ I) (v : J → Space I) :
    ∑ i, ‖middle e v i‖ ^ 2 ≤ (Fintype.card J : ℝ)^2 * ∑ j, ‖v j‖ ^ 2 := by
  have hi (i : J) : ‖middle e v i‖ ^ 2 ≤ Fintype.card J * ∑ j, ‖v j‖ ^ 2 := by
    refine (square_sum_bound _).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => create_bound _ _)
      (Nat.cast_nonneg _)
  have hs := Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => hi i)
  simpa only [Finset.card_univ,nsmul_eq_mul,← mul_assoc,sq] using hs

/-- A simultaneous exact implementation of every matrix in a family.
Only the endpoint maps see the control a. Norms are stated in squared
form so that independent registers can be summed directly. -/
theorem controlled {A : Type*} [Nonempty I] [Nonempty J] [DecidableEq J]
    (e : J × J ≃ I) (U : A → Matrix J J ℂ) (hu : ∀ a, (U a)ᴴ * U a = 1) :
    ∃ (encode : A → Register I →ₗᵢ[ℂ] Space I)
      (decode : A → Space I →ₗ[ℂ] Register I),
      (∀ a v, ‖decode a v‖ ^ 2 ≤ Fintype.card J * ‖v‖ ^ 2) ∧
      (∀ a (v : J → Register I) i, decode a (middle e (fun j => encode a (v j)) i) =
        ∑ j, U a i j • v j) := by
  have hp (a : A) : 0 < energy (coeff e (U a)) := by
    rw [unitary_energy e _ (hu a)]
    exact_mod_cast (Fintype.card_pos (α := J))
  choose enc henc using fun a => program _ (hp a)
  refine ⟨enc, fun a => decoder (coeff e (U a)) (enc a), ?_, ?_⟩
  · intro a v
    rw [← unitary_energy e _ (hu a)]
    exact decoder_bound _ _ _
  · intro a v i
    rw [middle,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [decode_create (henc a)]
    simp [coeff]

/-- A standard enumeration for a d-dimensional register. -/
theorem controlled_fin {d : ℕ} [NeZero d] {A : Type*}
    (U : A → Matrix (Fin d) (Fin d) ℂ) (hu : ∀ a, (U a)ᴴ * U a = 1) :
    ∃ (encode : A → Register (Fin (d*d)) →ₗᵢ[ℂ] Space (Fin (d*d)))
      (decode : A → Space (Fin (d*d)) →ₗ[ℂ] Register (Fin (d*d))),
      (∀ a v, ‖decode a v‖ ^ 2 ≤ (d : ℝ) * ‖v‖ ^ 2) ∧
      (∀ a (v : Fin d → Register (Fin (d*d))) i,
        decode a (middle finProdFinEquiv (fun j => encode a (v j)) i) =
          ∑ j, U a i j • v j) := by
  simpa only [Fintype.card_fin] using controlled finProdFinEquiv U hu

end PhasePrices.Plane
