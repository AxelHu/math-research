module

public import FourGame.Binary

@[expose] public section

/-!
# Perfect success from the tensor eigenvalue identity

For a tuple of Hermitian involutions we use products of their local
binary spectral projections. The probabilities are the squared norms
of the projected vectors. They sum to one for a unit vector, and
all wrong-parity outcomes have zero probability on an eigenstate.
-/

noncomputable section

namespace FourGame

open Finset
open scoped InnerProductSpace ComplexConjugate

variable {X I : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (A : I → Operator X)

def jointProj (o : I → Bool) : Operator (I → X) := jointOp (fun i => proj (A i) (o i))

def probability (v : Space (I → X)) (o : I → Bool) : ℝ := ‖jointProj A o v‖ ^ 2

theorem probability_nonneg (v : Space (I → X)) (o : I → Bool) :
    0 ≤ probability A v o := sq_nonneg _

theorem jointProj_symmetric (hs : ∀ i, (A i).IsSymmetric) (o : I → Bool) :
    (jointProj A o).IsSymmetric :=
  jointOp_symmetric _ (fun i => proj_symmetric (hs i) _)

theorem jointProj_idempotent (hi : ∀ i, Function.Involutive (A i)) (o : I → Bool) :
    (jointProj A o).comp (jointProj A o) = jointProj A o := by
  apply op_ext
  intro x
  simp only [LinearMap.comp_apply, jointProj, jointOp_ket, jointOp_product,
    fun i => proj_idempotent (hi i)]

theorem jointProj_complete : ∑ o, jointProj A o = LinearMap.id := by
  apply op_ext
  intro x
  apply PiLp.ext
  intro y
  have hloc (i : I) : (∑ b, (proj (A i) b (ket (x i))).ofLp (y i)) =
      (ket (x i)).ofLp (y i) := by
    rw [← coord_sum, ← LinearMap.sum_apply, proj_complete, LinearMap.id_apply]
  rw [LinearMap.sum_apply, coord_sum, LinearMap.id_apply]
  simp only [jointProj, jointOp_entries]
  rw [← Fintype.prod_sum (fun i b => (proj (A i) b (ket (x i))).ofLp (y i))]
  simp only [hloc]
  exact congrArg (fun z : Space (I → X) => z.ofLp y) (pureTensor_ket x)

theorem jointProj_times (hi : ∀ i, Function.Involutive (A i)) (o : I → Bool) :
    (jointProj A o).comp (jointOp A) = (∏ i, sign (o i)) • jointProj A o := by
  apply op_ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, jointProj, jointOp_ket, jointOp_product,
    fun i => proj_times (hi i), pureTensor_smul]

theorem probability_inner (hs : ∀ i, (A i).IsSymmetric)
    (hi : ∀ i, Function.Involutive (A i)) (v : Space (I → X)) (o : I → Bool) :
    (probability A v o : ℂ) = ⟪v, jointProj A o v⟫_ℂ := by
  have he : jointProj A o (jointProj A o v) = jointProj A o v :=
    LinearMap.congr_fun (jointProj_idempotent A hi o) v
  rw [probability, Complex.ofReal_pow]
  calc
    _ = ⟪jointProj A o v, jointProj A o v⟫_ℂ := (inner_self_eq_norm_sq_to_K _).symm
    _ = _ := by rw [jointProj_symmetric A hs o, he]

theorem probability_sum (hs : ∀ i, (A i).IsSymmetric)
    (hi : ∀ i, Function.Involutive (A i)) {v : Space (I → X)} (hv : ‖v‖ = 1) :
    ∑ o, probability A v o = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp only [probability_inner A hs hi, ← inner_sum, ← LinearMap.sum_apply,
    jointProj_complete, LinearMap.id_apply, inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one,
    one_pow]

theorem wrong_zero (hi : ∀ i, Function.Involutive (A i)) {v : Space (I → X)}
    {z : ℂ} (he : jointOp A v = z • v) {o : I → Bool} (ho : (∏ i, sign (o i)) ≠ z) :
    probability A v o = 0 := by
  have hh := LinearMap.congr_fun (jointProj_times A hi o) v
  rw [LinearMap.comp_apply, he, map_smul, LinearMap.smul_apply] at hh
  have hz : ((∏ i, sign (o i)) - z) • jointProj A o v = 0 := by
    rw [sub_smul, hh, sub_self]
  have hp := (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ho)
  simp [probability, hp]

theorem success (hs : ∀ i, (A i).IsSymmetric)
    (hi : ∀ i, Function.Involutive (A i)) {v : Space (I → X)} (hv : ‖v‖ = 1)
    {z : ℂ} (he : jointOp A v = z • v) :
    ∑ o : I → Bool with (∏ i, sign (o i)) = z, probability A v o = 1 := by
  refine Eq.trans ?_ (probability_sum A hs hi hv)
  apply sum_subset (filter_subset _ _)
  intro o ho hno
  exact wrong_zero A hi he (fun h => hno (mem_filter.mpr ⟨ho,h⟩))

end FourGame
