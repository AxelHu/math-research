import ConditionalPowers.OriginalGPRotations
import ConditionalPowers.OriginalOrthogonalReadout

/-! Locally in a semicircle, an orthogonal projection determines the
unit direction with inverse Lipschitz constant at most two. -/

noncomputable section
namespace ConditionalPowers.GPDirectionOperator

open Set Function Metric Topology OriginalGPRotations
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace

def line (v : Circle) := (P v).kerᗮ
def op (v : Circle) := (line v).starProjection

theorem span (v : Circle) : line v = Submodule.span ℝ {conj (v : ℂ)} := by
  have ker : (P v).ker = (Submodule.span ℝ {conj (v : ℂ)})ᗮ := by
    ext z
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,Complex.inner,
      starRingEnd_self_apply,mul_comm]
    rfl
  rw [line,ker,Submodule.orthogonal_orthogonal]

theorem rank (v : Circle) : Module.finrank ℝ (line v) = 1 := by
  obtain ⟨L,_⟩ := OriginalOrthogonalReadout.factor (P v) (onto v)
  exact L.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℝ)

/-- The doubled angle can be read off by evaluating the operator at 1. -/
theorem doubled (v : Circle) :
    2 * op v 1 = 1 + (conj (v : ℂ)) ^ 2 := by
  have unit : ‖conj (v : ℂ)‖ = 1 := by rw [Complex.norm_conj,Circle.norm_coe]
  have eq : op v = (Submodule.span ℝ {conj (v : ℂ)}).starProjection :=
    congrArg (fun K : Submodule ℝ ℂ => K.starProjection) (span v)
  rw [eq,Submodule.starProjection_unit_singleton ℝ unit,Complex.inner,
    starRingEnd_self_apply,one_mul]
  change 2 * ((v : ℂ).re • conj (v : ℂ)) = _
  rw [Complex.real_smul,Complex.re_eq_add_conj]
  calc
    _ = (v : ℂ) * conj (v : ℂ) + (conj (v : ℂ))^2 := by ring
    _ = _ := by rw [Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]

theorem lower (v w : Circle) :
    dist v w * ‖(v : ℂ) + (w : ℂ)‖ ≤ 2 * dist (op v) (op w) := by
  have eq : (conj (v : ℂ)) ^ 2 - (conj (w : ℂ)) ^ 2 = 2 * (op v - op w) 1 := by
    rw [ContinuousLinearMap.sub_apply,mul_sub,doubled,doubled]
    ring
  change dist (v : ℂ) (w : ℂ) * _ ≤ _
  rw [dist_eq_norm,dist_eq_norm]
  calc
    _ = ‖(conj (v : ℂ))^2 - (conj (w : ℂ))^2‖ := by
      rw [sq_sub_sq,norm_mul,← map_add,← map_sub,Complex.norm_conj,
        Complex.norm_conj,mul_comm]
    _ = 2 * ‖(op v - op w) 1‖ := by rw [eq,norm_mul,Complex.norm_ofNat]
    _ ≤ _ := by
      gcongr
      simpa using (op v - op w).le_opNorm 1

theorem close (v w : Circle) (h : dist v w ≤ 1) : dist v w ≤ 2 * dist (op v) (op w) := by
  have aux : 1 ≤ ‖(v : ℂ) + (w : ℂ)‖ := by
    have le := norm_add_le ((v : ℂ) + w) ((v : ℂ) - w)
    rw [show ((v : ℂ) + w) + ((v : ℂ) - w) = 2 * (v : ℂ) by ring,
      norm_mul,Complex.norm_ofNat,Circle.norm_coe] at le
    change dist (v : ℂ) (w : ℂ) ≤ 1 at h
    rw [dist_eq_norm] at h
    linarith
  exact (le_mul_of_one_le_right dist_nonneg aux).trans (lower v w)

theorem local_inverse {X Y : Type*} [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X]
    (F : X → Y) (estimate : ∀ v w, dist v w ≤ 1 → dist v w ≤ 2 * dist (F v) (F w))
    (E : Set Y) : dimH (F ⁻¹' E) ≤ dimH E := by
  let U := fun v : X => ball v (1/2)
  have localBound (u : X) : dimH ((F ⁻¹' E) ∩ U u) ≤ dimH E := by
    let f : U u → Y := fun v => F v
    have lowerLip : AntilipschitzWith 2 f := by
      apply AntilipschitzWith.of_le_mul_dist
      intro v w
      rw [NNReal.coe_ofNat]
      apply estimate
      have a : dist (v : X) u < 1/2 := mem_ball.mp v.property
      have b : dist (w : X) u < 1/2 := mem_ball.mp w.property
      linarith [dist_triangle_right (v : X) (w : X) u]
    have eq : (F ⁻¹' E) ∩ U u = Subtype.val '' (f ⁻¹' E) := by
      ext v
      constructor
      · rintro ⟨h,hv⟩
        exact ⟨⟨v,hv⟩,h,rfl⟩
      rintro ⟨x,hx,rfl⟩
      exact ⟨hx,x.property⟩
    rw [eq,isometry_subtype_coe.dimH_image]
    exact lowerLip.dimH_preimage_le E
  obtain ⟨A,ct,cover⟩ := countable_cover_nhds (U:=U)
    (fun x => ball_mem_nhds x (by norm_num : (0 : ℝ) < 1/2))
  have eq : F ⁻¹' E = ⋃ u ∈ A, (F ⁻¹' E) ∩ U u := by
    rw [← inter_iUnion₂,cover,inter_univ]
  rw [eq,dimH_bUnion ct]
  exact iSup₂_le fun u _ => localBound u

theorem inverse_bound (E : Set (ℂ →L[ℝ] ℂ)) : dimH (op ⁻¹' E) ≤ dimH E :=
  local_inverse op close E

end ConditionalPowers.GPDirectionOperator
