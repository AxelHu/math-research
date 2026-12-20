import ConditionalPowers.OriginalReturnScore

/-! A single neutral prefix tuple preserves every test space. Hence
precomposition by that placement preserves the actual derivative
image, rank, family score and variational value on the pulled-back
domain. -/

noncomputable section
open Set Real
open scoped Classical
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnClass

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : Sources F)

def direction (w : S.Tuple) : F →L[ℝ] F :=
  (S.e.toContinuousLinearMap.comp (S.joint w)).comp S.e.symm.toContinuousLinearMap

theorem direction_apply (w : S.Tuple) (v : S.Product) :
    S.direction w (S.e v) = S.e (S.joint w v) := by
  change S.e (S.joint w (S.e.symm (S.e v))) = _
  rw [S.e.symm_apply_apply]

theorem derivative (w : S.Tuple) (x : F) :
    HasFDerivAt (S.action w).move (S.direction w) x := by
  let z := S.e (fun i => translation (S.arm i) (w i).letters)
  exact (S.direction w).hasFDerivAt.const_add z

variable {S} {O : Set F} {w : S.Tuple}

theorem Test.preserve (P : S.Test) (hw : S.Fits S.labels O w) :
    P.plane.map (S.direction w).toLinearMap = P.plane := by
  have ok (i : S.I) : w i ∈ neutral (S.arm i) (componentLabel (S.arm i)) := hw.1 i
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change S.direction w (S.e x) ∈ P.plane
    rw [direction_apply]
    refine ⟨S.joint w x,?_,rfl⟩
    intro i _
    have h := P.inv i _ ((neutral_iff _ _).mp (ok i)) _ (hx i (mem_univ i))
    change rotation (S.arm i) (w i).letters (x i) ∈ P.V i at h
    rw [rotation_apply] at h
    simpa only [inv_smul_smul₀ (exp_pos _).ne'] using
      (P.V i).smul_mem (exp (w i).time)⁻¹ h
  · rintro _ ⟨x,hx,rfl⟩
    choose y hy he using fun i => lift_vector (S.arm i) (w i) (ok i) (P.inv i)
      (hx i (mem_univ i))
    exact ⟨S.e y,⟨y,fun i _ => hy i,rfl⟩,
      (S.direction_apply w y).trans (congrArg S.e (funext he))⟩

theorem Test.derivative_image (P : S.Test) (hw : S.Fits S.labels O w)
    {G : F → Y} (an : AnalyticOnNhd ℝ G O) (x : F) (hx : (S.action w).move x ∈ O) :
    P.plane.map (fderiv ℝ (G ∘ (S.action w).move) x).toLinearMap =
      P.plane.map (fderiv ℝ G ((S.action w).move x)).toLinearMap := by
  rw [((an _ hx).differentiableAt.hasFDerivAt.comp x (S.derivative w x)).fderiv]
  change P.plane.map ((fderiv ℝ G ((S.action w).move x)).toLinearMap.comp
    (S.direction w).toLinearMap) = _
  rw [Submodule.map_comp,P.preserve hw]

theorem Test.rank_change (P : S.Test) (hw : S.Fits S.labels O w)
    {G : F → Y} (an : AnalyticOnNhd ℝ G O) :
    P.rank ((S.action w).move ⁻¹' O) (G ∘ (S.action w).move) = P.rank O G := by
  apply congrArg sSup
  ext n
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(S.action w).move x,hx,congrArg (fun W : Submodule ℝ Y => Module.finrank ℝ W)
      (P.derivative_image hw an x hx).symm⟩
  · rintro ⟨y,hy,rfl⟩
    let f := (S.action w).move
    have h : f (f.symm y) ∈ O := by rwa [f.apply_symm_apply]
    refine ⟨f.symm y,h,?_⟩
    dsimp only
    rw [P.derivative_image hw an _ h]
    exact congrArg (fun z => Module.finrank ℝ (P.plane.map (fderiv ℝ G z).toLinearMap))
      (f.apply_symm_apply y)

theorem Axes.price_change (A : S.Axes) (hw : S.Fits S.labels O w)
    {G : F → Y} (an : AnalyticOnNhd ℝ G O) :
    A.price ((S.action w).move ⁻¹' O) (G ∘ (S.action w).move) = A.price O G := by
  funext B
  have e : A.atTest ((S.action w).move ⁻¹' O) (G ∘ (S.action w).move) B =
      A.atTest O G B := by
    funext P
    unfold Axes.atTest
    rw [P.rank_change hw an]
  rw [price,e,price]

theorem Axes.value_change (A : S.Axes) (hw : S.Fits S.labels O w)
    {G : F → Y} (an : AnalyticOnNhd ℝ G O) :
    A.value ((S.action w).move ⁻¹' O) (G ∘ (S.action w).move) = A.value O G := by
  rw [value,A.price_change hw an,value]

end ConditionalPowers.OriginalReturnProducts.Sources
