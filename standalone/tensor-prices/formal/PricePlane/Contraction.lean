module

public import PricePlane.Exterior

/-!
# The contraction and its Euclidean norm

We use the full exterior space for the controlled operation. For every
nonzero coefficient vector the image of the contraction equals its
kernel. This yields an exact factor of two in dimension with no rounding.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Matrix

variable {I : Type*} [LinearOrder I] [Fintype I]

def contract (x : I → ℂ) : Fock I := ∑ i, x i • remove i

def energy (x : I → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

theorem contract_create (x : I → ℂ) (j : I) :
    contract x * create j + create j * contract x = x j • (1 : Fock I) := by
  rw [contract, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, remove_create]
  simp [smul_ite]

theorem contract_remove (x : I → ℂ) (j : I) :
    contract x * remove j + remove j * contract x = 0 := by
  rw [contract, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, remove_remove,smul_zero,
    Finset.sum_const_zero]

theorem contract_square (x : I → ℂ) : contract x * contract x = 0 := by
  have h : contract x * contract x + contract x * contract x = 0 := by
    let D := contract x
    change D * contract x + contract x * D = 0
    rw [contract, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_add,D,contract_remove,
      smul_zero,Finset.sum_const_zero]
  ext i j
  exact add_self_eq_zero.mp (congrArg (fun m : Fock I => m i j) h)

/-- The canonical anticommutation identity in matrix form. -/
theorem contract_gram (x : I → ℂ) :
    contract x * (contract x)ᴴ + (contract x)ᴴ * contract x =
      (energy x : ℂ) • (1 : Fock I) := by
  have hadj : (contract x)ᴴ = ∑ j, star (x j) • create j := by
    simp [contract,conjTranspose_sum]
  rw [hadj, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    energy, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,← smul_add,contract_create,smul_smul,
    mul_comm,← starRingEnd_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq]

abbrev Space (I : Type*) := EuclideanSpace ℂ (Finset I)

/-- The matrix acts in ordered exterior coordinates with the standard
ℓ² inner product. -/
def act (M : Fock I) : Module.End ℂ (Space I) := Matrix.toEuclideanLin M

theorem act_mul (A B : Fock I) (v : Space I) : act (A * B) v = act A (act B v) :=
  DFunLike.congr_fun (Matrix.toLpLin_mul 2 2 2 A B) v

theorem act_adj (A : Fock I) : act Aᴴ = LinearMap.adjoint (act A) :=
  Matrix.toEuclideanLin_conjTranspose_eq_adjoint A

theorem act_add (A B : Fock I) (v : Space I) : act (A+B) v = act A v + act B v := by
  unfold act
  rw [map_add,LinearMap.add_apply]

theorem act_scalar (a : ℂ) (v : Space I) : act (a • (1 : Fock I)) v = a • v := by
  unfold act
  rw [map_smul,LinearMap.smul_apply]
  exact congrArg (a • ·) (DFunLike.congr_fun (Matrix.toLpLin_one (R := ℂ)
    (n := Finset I) 2) v)

theorem act_gram {M : Fock I} {a : ℝ}
    (h : M * Mᴴ + Mᴴ * M = (a : ℂ) • (1 : Fock I)) (v : Space I) :
    ‖act M v‖ ^ 2 + ‖act Mᴴ v‖ ^ 2 = a * ‖v‖ ^ 2 := by
  have he : act M (act Mᴴ v) + act Mᴴ (act M v) = (a : ℂ) • v := by
    rw [← act_mul,← act_mul,← act_add,h,act_scalar]
  have hi := congrArg (fun z => inner ℂ v z) he
  rw [inner_add_right,inner_smul_right,act_adj,
    LinearMap.adjoint_inner_right,← LinearMap.adjoint_adjoint (act M),
    LinearMap.adjoint_inner_right] at hi
  simp only [LinearMap.adjoint_adjoint,inner_self_eq_norm_sq_to_K] at hi
  rw [act_adj, add_comm]
  apply Complex.ofReal_injective
  push_cast
  exact hi

theorem act_bound {M : Fock I} {a : ℝ}
    (h : M * Mᴴ + Mᴴ * M = (a : ℂ) • (1 : Fock I)) (v : Space I) :
    ‖act M v‖ ^ 2 ≤ a * ‖v‖ ^ 2 := by
  rw [← act_gram h v]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem create_bound (i : I) (v : Space I) : ‖act (create i) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h : create i * (create i)ᴴ + (create i)ᴴ * create i = ((1 : ℝ) : ℂ) • (1 : Fock I) := by
    rw [create_adj,add_comm,remove_create,ite_eq_left rfl,Complex.ofReal_one,one_smul]
  simpa using act_bound h v

end PhasePrices.Plane
