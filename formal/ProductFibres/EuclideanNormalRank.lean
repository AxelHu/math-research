import ProductFibres.NormalImmersion
import ProductFibres.NormalRank
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! For Euclidean spheres the normal field is itself an immersion on every
immersed spherical patch: it is the (scaled) linear Riesz embedding.
The independent-normal rank requirement therefore follows explicitly. -/
noncomputable section
namespace ProductFibres.EuclideanNormalRank
open MeasureTheory Set Filter Topology NormalImmersion
open scoped RealInnerProductSpace
variable {P V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [FiniteDimensional ℝ P] [Nontrivial P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem hasStrictFDerivAt_euclideanNorm (x : V) (hx : 0<‖x‖) :
    HasStrictFDerivAt (fun y : V=>‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).sqrt (pow_ne_zero _ hx.ne')
  have h' : (1/(2*‖x‖)) • ((2:ℝ) • innerSL ℝ x)=‖x‖⁻¹ • innerSL ℝ x := by
    rw [smul_smul]
    congr 1
    field_simp [hx.ne']
  have hh : HasStrictFDerivAt (fun y : V=>‖y‖) ((1/(2*‖x‖)) • ((2:ℝ) • innerSL ℝ x)) x := by
    simpa only [Real.sqrt_sq (norm_nonneg _),←Nat.cast_smul_eq_nsmul ℝ,Nat.cast_ofNat] using h
  exact h' ▸ hh

def normalField (g : P→V) (p : V) (r : ℝ) (x : P) : V→L[ℝ] ℝ :=
  r⁻¹ • innerSL ℝ (g x-p)

theorem euclidean_normals_span_strictly_larger
    (g : P→V) (z : P) (p : V) {r : ℝ} (hr : 0<r)
    {D : P→L[ℝ] V} (hD : HasStrictFDerivAt g D z) (hInj : Function.Injective D)
    (hSphere : ∀ᶠ x in 𝓝 z,‖g x-p‖=r)
    (S : Submodule ℝ (V→L[ℝ] ℝ))
    (hAff : ∀ᶠ x in 𝓝 z,normalField g p r x-normalField g p r z∈S) :
    Module.finrank ℝ P<Module.finrank ℝ S := by
  let L : V→L[ℝ] (V→L[ℝ] ℝ) := r⁻¹ • innerSL ℝ
  have hL : Function.Injective L := by
    intro x y h
    have H := smul_right_injective (V→L[ℝ] ℝ) (inv_ne_zero hr.ne') h
    exact (InnerProductSpace.toDualMap ℝ V).injective H
  have hNormalD : HasStrictFDerivAt (normalField g p r) (L.comp D) z :=
    L.hasStrictFDerivAt.comp z (hD.sub_const p)
  refine immersed_normals_span_strictly_larger _ z _ hNormalD (hL.comp hInj) S hAff ?_
  filter_upwards [hSphere] with x hx
  refine ⟨g x-p,?_ ,?_ ,?_⟩
  · have h := (hasStrictFDerivAt_euclideanNorm (g x-p) (by rwa [hx])).hasFDerivAt
    simpa only [normalField,hx] using h
  · intro y
    change r⁻¹ * inner ℝ (g x-p) y≤‖y‖
    have H := mul_le_mul_of_nonneg_left (real_inner_le_norm (g x-p) y) (inv_nonneg.mpr hr.le)
    rwa [hx,←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul] at H
  · change r⁻¹ * inner ℝ (g x-p) (g x-p)=‖g x-p‖
    rw [real_inner_self_eq_norm_sq,hx]
    field_simp [hr.ne']

#print axioms hasStrictFDerivAt_euclideanNorm
#print axioms euclidean_normals_span_strictly_larger

/-- Actual anchor selection for an immersed Euclidean spherical patch
in an arbitrary open chart. The number of certified normal differences
is one more than the immersion rank. -/
theorem euclidean_dense_anchors_from_immersed_patch
    (g : P→V) (hC : Continuous g) (p : V) {r : ℝ} (hr : 0<r)
    (s denseAnchors : Set P) (hOpen : IsOpen s) (hDense : Dense denseAnchors)
    (z : s) {D : P→L[ℝ] V} (hD : HasStrictFDerivAt g D z) (hInj : Function.Injective D)
    (hSphere : ∀ x∈s,‖g x-p‖=r) :
    ∃ (J : (Fin (Module.finrank ℝ P+1)→ℝ)→L[ℝ] V)
      (q : (Fin (Module.finrank ℝ P+1)→P) × P),
      (∀ i,q.1 i∈s ∩ denseAnchors) ∧ q.2∈s ∩ denseAnchors ∧
      (NormalRank.normalJacobian (normalField g p r) J q).IsInvertible := by
  let S := Submodule.span ℝ (Set.range (fun x : s=>normalField g p r x-normalField g p r z))
  have hN : ∀ᶠ x in 𝓝 (z:P),x∈s := hOpen.mem_nhds z.2
  have hSphere' := hN.mono (fun x hx=>hSphere x hx)
  have hAff : ∀ᶠ x in 𝓝 (z:P),normalField g p r x-normalField g p r z∈S :=
    hN.mono fun x hx=>Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  have hRank := euclidean_normals_span_strictly_larger g z p hr hD hInj hSphere' S hAff
  have hCnorm : Continuous (normalField g p r) := by unfold normalField; fun_prop
  exact NormalRank.dense_anchors_from_normal_rank (normalField g p r) hCnorm
    s denseAnchors hOpen hDense z (Nat.succ_le_of_lt hRank)

#print axioms euclidean_dense_anchors_from_immersed_patch

end ProductFibres.EuclideanNormalRank
