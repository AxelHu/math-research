module

public import PriceTrunc.Threshold

/-!
# Flat reduced states and discarded mass

A joint vector has coordinates (local index, environment index).
The one-site reduced operator is the sum of the rank-one operators
formed from its environment columns. Flatness is the exact operator
identity ρ = I/d, on the local support after compression.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Truncation

open Finset Module Real
open scoped InnerProductSpace ComplexConjugate

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]

def column (V : Register (κ × σ)) (j : σ) : Register κ :=
  WithLp.toLp 2 fun i => V.ofLp (i,j)

/-- Apply a local operator without changing the environment. -/
def localApply (A : Register ι →L[ℂ] Register κ) (V : Register (ι × σ)) :
    Register (κ × σ) :=
  WithLp.toLp 2 fun ij => (A (column V ij.2)).ofLp ij.1

omit [Fintype ι] in
theorem localApply_sq (A : Register ι →L[ℂ] Register κ) (V : Register (ι × σ)) :
    ‖localApply A V‖^2 = ∑ j, ‖A (column V j)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun j _ => (EuclideanSpace.norm_sq_eq (A (column V j))).symm

def reduced (V : Register (κ × σ)) : Module.End ℂ (Register κ) where
  toFun u := ∑ j, ⟪column V j,u⟫_ℂ • column V j
  map_add' u v := by simp only [inner_add_right,add_smul,sum_add_distrib]
  map_smul' c u := by simp only [inner_smul_right,mul_smul,smul_sum,RingHom.id_apply]

def Flat (V : Register (κ × σ)) : Prop :=
  reduced V = (Fintype.card κ : ℂ)⁻¹ • LinearMap.id

theorem reduced_inner (V : Register (κ × σ)) (u : Register κ) :
    ⟪u,reduced V u⟫_ℂ = ((∑ j, ‖⟪u,column V j⟫_ℂ‖^2 : ℝ) : ℂ) := by
  change ⟪u,∑ j, ⟪column V j,u⟫_ℂ • column V j⟫_ℂ = _
  rw [inner_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_right,mul_comm,← inner_conj_symm (column V j) u,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem Flat.quadratic {V : Register (κ × σ)} (hV : Flat V) (u : Register κ) :
    (∑ j, ‖⟪u,column V j⟫_ℂ‖^2) = ‖u‖^2 / Fintype.card κ := by
  apply Complex.ofReal_injective
  rw [← reduced_inner,hV,LinearMap.smul_apply,LinearMap.id_apply,inner_smul_right,
    inner_self_eq_norm_sq_to_K,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,
    inv_mul_eq_div]
  rfl

theorem projection_parseval (K : Submodule ℂ (Register κ))
    {τ : Type*} [Fintype τ] (e : OrthonormalBasis τ ℂ K) (v : Register κ) :
    ‖K.starProjection v‖^2 = ∑ i, ‖⟪(e i : Register κ),v⟫_ℂ‖^2 := by
  change ‖K.orthogonalProjectionOnto v‖^2 = _
  rw [← e.sum_sq_norm_inner_right]
  refine sum_congr rfl fun i _ => ?_
  have he := (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal v)
    (e i) (e i).property
  rw [inner_sub_right] at he
  change ‖⟪(e i : Register κ),K.starProjection v⟫_ℂ‖^2 = _
  rw [← sub_eq_zero.mp he]

/-- Every orthogonal projection retains exactly the normalized rank. -/
theorem Flat.projected_sq {V : Register (κ × σ)} (hV : Flat V)
    (K : Submodule ℂ (Register κ)) :
    ‖localApply K.starProjection V‖^2 = (finrank ℂ K : ℝ) / Fintype.card κ := by
  let e := stdOrthonormalBasis ℂ K
  rw [localApply_sq]
  simp only [projection_parseval K e]
  rw [sum_comm]
  simp only [hV.quadratic,Submodule.norm_coe,OrthonormalBasis.norm_eq_one,
    one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div]

theorem complement_range (K : Submodule ℂ (Register κ)) :
    LinearMap.range ((1 - K.starProjection).toLinearMap) = Kᗮ := by
  rw [ContinuousLinearMap.one_def,← K.starProjection_orthogonal]
  exact Kᗮ.range_starProjection

theorem Flat.discarded_sq {V : Register (κ × σ)} (hV : Flat V)
    (K : Submodule ℂ (Register κ)) :
    ‖localApply (1 - K.starProjection) V‖^2 = (finrank ℂ Kᗮ : ℝ) / Fintype.card κ := by
  rw [ContinuousLinearMap.one_def,← K.starProjection_orthogonal,hV.projected_sq]

end PhasePrices.Truncation
