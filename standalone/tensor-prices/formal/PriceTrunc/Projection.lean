module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-!
# Hilbert–Schmidt energy and nested left projections

The domain of a rectangular matrix is a finite complex coordinate
space. We use continuous linear maps, so the norm on a matrix is the
operator norm. The Hilbert–Schmidt energy is the unnormalized sum
of squared column norms.
-/

namespace PhasePrices.Truncation

open Finset
open scoped InnerProductSpace

abbrev Register (ι : Type*) := EuclideanSpace ℂ ι

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def hsSq (B : Register ι →L[ℂ] E) : ℝ :=
  ∑ i, ‖B (EuclideanSpace.basisFun ι ℂ i)‖ ^ 2

theorem hsSq_nonneg (B : Register ι →L[ℂ] E) : 0 ≤ hsSq B :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem norm_apply_sq_le (B : Register ι →L[ℂ] E) (v : Register ι) :
    ‖B v‖ ^ 2 ≤ hsSq B * ‖v‖ ^ 2 := by
  let e := EuclideanSpace.basisFun ι ℂ
  have he : (∑ i, v.ofLp i • e i) = v := by
    simpa only [e,EuclideanSpace.basisFun_repr] using e.sum_repr v
  have hle : ‖B v‖ ≤ ∑ i, ‖B (e i)‖ * ‖v.ofLp i‖ := by
    conv_lhs => rw [← he,map_sum]
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => ?_)
    rw [map_smul,norm_smul,mul_comm]
  rw [EuclideanSpace.norm_sq_eq v]
  exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hle)).mpr hle).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖B (e i)‖) (fun i => ‖v.ofLp i‖))

theorem hsSq_le_card (B : Register ι →L[ℂ] E) (hb : ‖B‖ ≤ 1) :
    hsSq B ≤ Fintype.card ι := by
  have h (i : ι) : ‖B (EuclideanSpace.basisFun ι ℂ i)‖ ^ 2 ≤ 1 := by
    have he := B.le_opNorm (EuclideanSpace.basisFun ι ℂ i)
    rw [OrthonormalBasis.norm_eq_one,mul_one] at he
    simpa only [one_pow] using ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (he.trans hb))
  simpa only [hsSq,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    (sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => h i)

variable [FiniteDimensional ℂ E]

theorem project_mem (K : Submodule ℂ E) (u : E) : K.starProjection u ∈ K :=
  (K.orthogonalProjectionOnto u).property

theorem nested_energy {K L : Submodule ℂ E} (hle : L ≤ K) (u : E) :
    ‖K.starProjection u - L.starProjection u‖^2 + ‖L.starProjection u‖^2 =
      ‖K.starProjection u‖^2 := by
  have he : K.starProjection (L.starProjection u) = L.starProjection u :=
    Submodule.starProjection_eq_self_iff.mpr (hle (project_mem L u))
  have hl : L.starProjection (L.starProjection u) = L.starProjection u :=
    Submodule.starProjection_eq_self_iff.mpr (project_mem L u)
  have hp : ⟪K.starProjection u,L.starProjection u⟫_ℂ =
      ⟪L.starProjection u,L.starProjection u⟫_ℂ := by
    rw [K.inner_starProjection_left_eq_right,he,L.inner_starProjection_left_eq_right,hl]
  rw [norm_sub_sq (𝕜 := ℂ),hp,inner_self_eq_norm_sq]
  ring

theorem hsSq_nested (B : Register ι →L[ℂ] E) {K L : Submodule ℂ E} (hle : L ≤ K) :
    hsSq ((K.starProjection.comp B) - (L.starProjection.comp B)) +
      hsSq (L.starProjection.comp B) = hsSq (K.starProjection.comp B) := by
  unfold hsSq
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => nested_energy hle _

end PhasePrices.Truncation
