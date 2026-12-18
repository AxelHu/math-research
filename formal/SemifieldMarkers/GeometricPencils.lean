import SemifieldMarkers.RectangularPencil
import SemifieldMarkers.DirectionMix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace SemifieldMarkers.GeometricPencils

open Finset MvPolynomial Module SemifieldMarkers.FiniteGeometry
open scoped BigOperators Classical

variable {k : Type*} [Field k]

theorem sum_single_smul {r : ℕ} (x : Fin r → k) :
    (∑ i, x i • Pi.single i 1) = x := by
  funext j
  simp [Pi.single_apply]

noncomputable def linearPencil {r a b : ℕ}
    (L : (Fin r → k) →ₗ[k] Matrix (Fin a) (Fin b) k) :
    Matrix (Fin a) (Fin b) (MvPolynomial (Fin r) k) :=
  fun i j => ∑ ℓ, C (L (Pi.single ℓ 1) i j)*X ℓ

theorem pencil_homogeneous {r a b : ℕ}
    (L : (Fin r → k) →ₗ[k] Matrix (Fin a) (Fin b) k) (i j) :
    (linearPencil L i j).IsHomogeneous 1 := by
  unfold linearPencil
  apply IsHomogeneous.sum
  intro ℓ _
  exact (isHomogeneous_X k ℓ).C_mul _

theorem linearPencil_eval {r a b : ℕ}
    (L : (Fin r → k) →ₗ[k] Matrix (Fin a) (Fin b) k) (x : Fin r → k) :
    (fun i j => eval x (linearPencil L i j)) = L x := by
  ext i j
  conv_rhs => rw [← sum_single_smul x]
  simp only [linearPencil,map_sum,map_mul,eval_C,eval_X,Matrix.sum_apply,
    map_smul,Matrix.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro ℓ _
  ring

theorem pencil_determinant_zero {r n : ℕ}
    (L : (Fin r → k) →ₗ[k] Matrix (Fin (n+1)) (Fin (n+1)) k)
    (h : ∀ x, x≠0 → Function.Injective (L x).mulVec) (x : Fin r → k) :
    eval x (linearPencil L).det = 0 ↔ x=0 := by
  rw [RingHom.map_det]
  rw [show (eval x).mapMatrix (linearPencil L) = L x from linearPencil_eval L x]
  constructor
  · intro hz
    by_contra hn
    obtain ⟨y,hy,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    exact hy (h x hn (hm.trans (Matrix.mulVec_zero _).symm))
  · rintro rfl
    rw [map_zero,Matrix.det_zero]; exact ⟨0⟩

section Geometry

variable {U V Z W : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]
  [AddCommGroup W] [Module k W]
  [FiniteDimensional k V] [FiniteDimensional k W]

variable (g : Graphs k U V Z W)

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem upper_row_injective (h : NZDir g.H) :
    Function.Injective (g.B (g.J h.val.val)) := by
  apply SemifieldMarkers.MovementEnds.row_nonsingular g.B g.hB
  intro he
  apply h.property
  exact Subtype.ext (g.hJ (he.trans g.J.map_zero.symm))

noncomputable def upperRowEquiv (h : NZDir g.H) : V ≃ₗ[k] W :=
  LinearEquiv.ofBijective (g.B (g.J h.val.val))
    ⟨upper_row_injective g h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank g.hdim).mp
      (upper_row_injective g h)⟩

noncomputable def linearCentre (h : NZDir g.H) : U →ₗ[k] V :=
  ((upperRowEquiv g h).symm.toLinearMap.comp g.L).comp (g.F h.val.val)

noncomputable def shiftCentre (h : NZDir g.H) : V :=
  (upperRowEquiv g h).symm (g.C h.val.val)

theorem linearCentre_eq (h : NZDir g.H) (y : U) :
    g.B (g.J h.val.val) (linearCentre g h y) = g.L (g.F h.val.val y) :=
  (upperRowEquiv g h).apply_symm_apply _

theorem linearCentre_injective (h : NZDir g.H) :
    Function.Injective (linearCentre g h) := by
  apply (upperRowEquiv g h).symm.injective.comp
  apply g.hL.comp
  exact SemifieldMarkers.MovementEnds.row_nonsingular g.F g.hF _ (fun he => h.property (Subtype.ext he))

theorem fullCentre_affine (h : NZDir g.H) (y : U) :
    fullCentre g h y = shiftCentre g h + linearCentre g h y := by
  apply upper_row_injective g h
  have hFull := upper_centre_eq g.B g.F g.J g.L g.C g.hJ g.hdim g.hB y h.val.val
    (fun he => h.property (Subtype.ext he))
  change g.B (g.J h.val.val) (fullCentre g h y) = _
    at hFull
  rw [hFull,map_add,linearCentre_eq,add_comm]
  congr 1
  exact ((upperRowEquiv g h).apply_symm_apply (g.C h.val.val)).symm

/-- The no-static-midpoint premise of the rectangular determinant
argument holds for the actual lower product and high row pairing. -/
theorem geometry_linearCentre_moves [FiniteDimensional k U] [FiniteDimensional k Z]
    (hLproper : LinearMap.range g.L < ⊤)
    (hdim : finrank k V < finrank k g.H + finrank k U)
    (h₀ : NZDir g.H) :
    ∃ y h, linearCentre g h y ≠ linearCentre g h₀ y := by
  by_contra! hStatic
  have hp (h : g.H) (y : U) :
      g.B (g.J h.val) (linearCentre g h₀ y) ∈ LinearMap.range g.L := by
    by_cases hh : h=0
    · simp [hh]
    · rw [← hStatic y ⟨h,hh⟩,linearCentre_eq g ⟨h,hh⟩ y]
      exact LinearMap.mem_range_self _ _
  exact hdim.not_ge (SemifieldMarkers.MovementEnds.rectangle_obstruction
    g.J (linearCentre g h₀) g.B g.H (LinearMap.range g.L) g.hJ
    (linearCentre_injective g h₀) g.hB g.hdim hLproper hp)

omit [FiniteDimensional k V] in
/-- The square argument's coverage premise comes directly from the
actual geometric dimension inequality, not from a matrix sampling
or a generic-rank assumption. -/
theorem geometry_square_covers [FiniteDimensional k U]
    (hdim : finrank k W < finrank k g.H + finrank k (LinearMap.range g.L))
    (z : V) :
    ∃ h : NZDir g.H, ∃ w : Z, g.B (g.J h.val.val) z = g.L w := by
  obtain ⟨h,hh,hw⟩ := SemifieldMarkers.MovementEnds.through_range g.J g.B g.H (LinearMap.range g.L) hdim z
  obtain ⟨w,hw⟩ := hw
  exact ⟨⟨h,hh⟩,w,hw.symm⟩

end Geometry

section Coordinates

variable {U V W : Type*} [AddCommGroup U] [Module k U]
   [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

noncomputable def conjugateLinear {a b : ℕ}
    (E : U ≃ₗ[k] (Fin a → k)) (D : V ≃ₗ[k] (Fin b → k)) :
    (U →ₗ[k] V) →ₗ[k] ((Fin a → k) →ₗ[k] (Fin b → k)) where
  toFun L := D.toLinearMap.comp (L.comp E.symm.toLinearMap)
  map_add' L M := by
    ext x
    simp
  map_smul' c L := by
    apply LinearMap.ext
    intro x
    change D (c • L (E.symm x)) = c • D (L (E.symm x))
    exact D.map_smul c _

noncomputable def conjugateMap {a b : ℕ}
    (E : U ≃ₗ[k] (Fin a → k)) (D : V ≃ₗ[k] (Fin b → k)) :
    (U →ₗ[k] V) →ₗ[k] Matrix (Fin b) (Fin a) k :=
  LinearMap.toMatrix'.toLinearMap.comp (conjugateLinear E D)

theorem conjugate_mulVec {a b : ℕ}
    (E : U ≃ₗ[k] (Fin a → k)) (D : V ≃ₗ[k] (Fin b → k))
    (L : U →ₗ[k] V) (x : Fin a → k) :
    (conjugateMap E D L).mulVec x = D (L (E.symm x)) := by
  change (LinearMap.toMatrix' (conjugateLinear E D L)).mulVec x = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem conjugate_injective {a b : ℕ}
    (E : U ≃ₗ[k] (Fin a → k)) (D : V ≃ₗ[k] (Fin b → k))
    (L : U →ₗ[k] V) (hL : Function.Injective L) :
    Function.Injective (conjugateMap E D L).mulVec := by
  intro x y h
  rw [conjugate_mulVec,conjugate_mulVec] at h
  exact E.symm.injective (hL (D.injective h))

noncomputable def affineInputPencil {r n : ℕ}
    (D : (Fin r → k) →ₗ[k] (Fin n → k)) :
    Fin n → MvPolynomial (Fin r) k :=
  fun i => ∑ j, C (D (Pi.single j 1) i)*X j

theorem affineInputPencil_degree {r n : ℕ}
    (D : (Fin r → k) →ₗ[k] (Fin n → k)) (i) :
    (affineInputPencil D i).totalDegree ≤ 1 := by
  unfold affineInputPencil
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

theorem affineInputPencil_eval {r n : ℕ}
    (D : (Fin r → k) →ₗ[k] (Fin n → k)) (x : Fin r → k) :
    (fun i => eval x (affineInputPencil D i)) = D x := by
  funext i
  conv_rhs => rw [← sum_single_smul x]
  simp only [affineInputPencil,map_sum,map_mul,eval_C,eval_X,Finset.sum_apply,
    map_smul,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro j _
  ring

end Coordinates


section ActualPencils

variable {U V Z W : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]
  [AddCommGroup W] [Module k W]
  [FiniteDimensional k V] [FiniteDimensional k W]

variable (g : Graphs k U V Z W) {r m n l : ℕ}
variable (eH : g.H ≃ₗ[k] (Fin r → k)) (eU : U ≃ₗ[k] (Fin m → k))
variable (eV : V ≃ₗ[k] (Fin (n+1) → k)) (eW : W ≃ₗ[k] (Fin (n+1) → k))
variable (eZ : Z ≃ₗ[k] (Fin l → k))

noncomputable def dirOf (x : Fin r → k) (h : x≠0) : NZDir g.H :=
  ⟨eH.symm x,fun he => h (eH.symm.injective (he.trans eH.symm.map_zero.symm))⟩

noncomputable def highPencil :
    Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin r) k) :=
  linearPencil ((conjugateMap eV eW).comp (g.B.comp (g.J.comp
    (g.H.subtype.comp eH.symm.toLinearMap))))

noncomputable def lowPencil :
    Matrix (Fin l) (Fin m) (MvPolynomial (Fin r) k) :=
  linearPencil ((conjugateMap eU eZ).comp (g.F.comp (g.H.subtype.comp eH.symm.toLinearMap)))

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem highPencil_isHomogeneous (i j) : (highPencil g eH eV eW i j).IsHomogeneous 1 :=
  pencil_homogeneous _ _ _

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem lowPencil_isHomogeneous (i j) : (lowPencil g eH eU eZ i j).IsHomogeneous 1 :=
  pencil_homogeneous _ _ _

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem highPencil_eval (x : Fin r → k) (z : Fin (n+1) → k) :
    ((eval x).mapMatrix (highPencil g eH eV eW)).mulVec z =
      eW (g.B (g.J (eH.symm x).val) (eV.symm z)) := by
  rw [show (eval x).mapMatrix (highPencil g eH eV eW) =
    conjugateMap eV eW (g.B (g.J (eH.symm x).val)) from linearPencil_eval _ _]
  exact conjugate_mulVec _ _ _ _

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem lowPencil_eval (x : Fin r → k) (y : Fin m → k) :
    ((lowPencil g eH eU eZ).map (eval x)).mulVec y =
      eZ (g.F (eH.symm x).val (eU.symm y)) := by
  rw [show (lowPencil g eH eU eZ).map (eval x) =
    conjugateMap eU eZ (g.F (eH.symm x).val) from linearPencil_eval _ _]
  exact conjugate_mulVec _ _ _ _

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem highPencil_determinant (x : Fin r → k) :
    eval x (highPencil g eH eV eW).det=0 ↔ x=0 := by
  apply pencil_determinant_zero
  intro u hu
  exact conjugate_injective _ _ _ (upper_row_injective g (dirOf g eH u hu))

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem lowPencil_determinant (hm : 0 < m) (eZ : Z ≃ₗ[k] (Fin m → k)) (x : Fin r → k) :
    eval x (lowPencil g eH eU eZ).det=0 ↔ x=0 := by
  rw [RingHom.map_det]
  change (Matrix.map _ (eval x)).det=0 ↔ x=0
  have hEval (z : Fin m → k) := lowPencil_eval g eH eU eZ x z
  refine ⟨?_,?_⟩
  · intro h
    by_contra hx
    have hM : Function.Injective ((lowPencil g eH eU eZ).map (eval x)).mulVec := by
      intro a b hab
      rw [hEval a,hEval b] at hab
      have hdir : (eH.symm x).val ≠ 0 := fun he => (dirOf g eH x hx).property (Subtype.ext he)
      exact eU.symm.injective (SemifieldMarkers.MovementEnds.row_nonsingular g.F g.hF _ hdir
        (eZ.injective hab))
    obtain ⟨v,hv,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    exact hv (hM (hzero.trans (Matrix.mulVec_zero _).symm))
  · rintro rfl
    have hM : (lowPencil g eH eU eZ).map (eval (0 : Fin r → k)) = 0 := by
      rw [show (lowPencil g eH eU eZ).map (eval (0 : Fin r → k)) =
        conjugateMap eU eZ (g.F (eH.symm 0).val) from linearPencil_eval _ _]
      simp
    rw [hM,Matrix.det_zero]
    exact ⟨⟨0,hm⟩⟩


noncomputable def coordCentreLinear (x : Fin r → k) : Matrix (Fin (n+1)) (Fin m) k :=
  if h : x≠0 then conjugateMap eU eV (linearCentre g (dirOf g eH x h)) else 0

noncomputable def coordCentreShift (x : Fin r → k) : Fin (n+1) → k :=
  if h : x≠0 then eV (shiftCentre g (dirOf g eH x h)) else 0

theorem coordCentreLinear_eq (x : Fin r → k) (hx : x≠0) (y : Fin m → k) :
    (coordCentreLinear g eH eU eV x).mulVec y =
      eV (linearCentre g (dirOf g eH x hx) (eU.symm y)) := by
  rw [coordCentreLinear,dif_pos hx,conjugate_mulVec]

theorem coordCentreShift_eq (x : Fin r → k) (hx : x≠0) :
    coordCentreShift g eH eV x = eV (shiftCentre g (dirOf g eH x hx)) := by
  rw [coordCentreShift,dif_pos hx]

theorem coordCentre_eq (x : Fin r → k) (hx : x≠0) (y : Fin m → k) :
    coordCentreShift g eH eV x + (coordCentreLinear g eH eU eV x).mulVec y =
      eV (fullCentre g (dirOf g eH x hx) (eU.symm y)) := by
  rw [coordCentreShift_eq g eH eV x hx,coordCentreLinear_eq g eH eU eV x hx,
      fullCentre_affine,map_add]

omit [FiniteDimensional k V] [FiniteDimensional k W] in
noncomputable def coordRightHandSide (y : Fin m → k) :
    Fin (n+1) → MvPolynomial (Fin r) k :=
  affineInputPencil (eW.toLinearMap.comp
    ((((g.L.comp (g.F.flip (eU.symm y))) + g.C).comp g.H.subtype).comp eH.symm.toLinearMap))

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem coordRhs_degree (y : Fin m → k) (i : Fin (n+1)) :
    (coordRightHandSide g eH eU eW y i).totalDegree ≤ 1 :=
  affineInputPencil_degree _ _

theorem actual_pencil_solves (x : Fin r → k) (hx : x≠0) (y : Fin m → k) :
    ((eval x).mapMatrix (highPencil g eH eV eW)).mulVec
      (coordCentreShift g eH eV x + (coordCentreLinear g eH eU eV x).mulVec y) =
      (fun i => eval x (coordRightHandSide g eH eU eW y i)) := by
  rw [coordCentre_eq g eH eU eV x hx,highPencil_eval,eV.symm_apply_apply,
    coordRightHandSide,affineInputPencil_eval]
  change eW (g.B (g.J (eH.symm x).val)
      (fullCentre g (dirOf g eH x hx) (eU.symm y))) =
      eW (g.L (g.F (eH.symm x).val (eU.symm y))+g.C (eH.symm x).val)
  congr 1
  exact upper_centre_eq g.B g.F g.J g.L g.C g.hJ g.hdim g.hB _ _
    (fun he => (dirOf g eH x hx).property (Subtype.ext he))

theorem actual_linear_pencil_compatibility
    (x : Fin r → k) (hx : x≠0) (y : Fin m → k) :
    ((eval x).mapMatrix (highPencil g eH eV eW)).mulVec
      ((coordCentreLinear g eH eU eV x).mulVec y) =
      (conjugateMap eZ eW g.L).mulVec
        (((lowPencil g eH eU eZ).map (eval x)).mulVec y) := by
  rw [coordCentreLinear_eq g eH eU eV x hx,highPencil_eval,eV.symm_apply_apply,
      lowPencil_eval,conjugate_mulVec,eZ.symm_apply_apply]
  exact congrArg eW (linearCentre_eq g (dirOf g eH x hx) (eU.symm y))

omit [FiniteDimensional k V] in
theorem actual_square_pencil_coverage [FiniteDimensional k U]
    (hdim : finrank k W < finrank k g.H + finrank k (LinearMap.range g.L))
    (z : Fin (n+1) → k) :
    ∃ x w, x≠0 ∧ ((eval x).mapMatrix (highPencil g eH eV eW)).mulVec z =
      (conjugateMap eZ eW g.L).mulVec w := by
  obtain ⟨h,w,hw⟩ := geometry_square_covers g hdim (eV.symm z)
  have hx : eH h.val ≠ 0 := fun he => h.property (eH.injective (he.trans eH.map_zero.symm))
  refine ⟨eH h.val,eZ w,hx,?_⟩
  rw [highPencil_eval,conjugate_mulVec,eH.symm_apply_apply,eZ.symm_apply_apply,hw]

end ActualPencils


section ActualMotion

variable {U V Z W : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]
  [AddCommGroup W] [Module k W]
  [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
  [Fintype k]

variable (g : Graphs k U V Z W) {r m n : ℕ}
variable (eH : g.H ≃ₗ[k] (Fin r → k)) (eU : U ≃ₗ[k] (Fin (m+1) → k))
variable (eV : V ≃ₗ[k] (Fin (n+1) → k)) (eW : W ≃ₗ[k] (Fin (n+1) → k))

include eW in
/-- Square-pencil motion on the original geometric graph coordinates,
including the affine shear. Each square linear system is built from
the bilinear products, not assumed to be a generic pencil. -/
theorem actual_square_motion
    (eZ : Z ≃ₗ[k] (Fin (m+1) → k))
    (hr : 0 < r) (hdim : n+1 < 2*r) (hm : m < n)
    (hx : finrank k W < finrank k g.H + finrank k (LinearMap.range g.L))
    (x₀ : Fin r → k) (hx₀ : x₀≠0)
    (P : MvPolynomial (Fin (n+1)) k) (hp : 0 < P.totalDegree)
    (hq : P.totalDegree*(n+1+(m+1)) < Fintype.card k) :
    ∃ y x₁ x₂, x₁≠0 ∧ x₂≠0 ∧
      eval (coordCentreShift g eH eV x₁ + (coordCentreLinear g eH eU eV x₁).mulVec y) P -
        eval (coordCentreShift g eH eV x₁) P ≠
      eval (coordCentreShift g eH eV x₂ + (coordCentreLinear g eH eU eV x₂).mulVec y) P -
        eval (coordCentreShift g eH eV x₂) P := by
  exact SemifieldMarkers.SquareMovement.square_affine_movement hr hdim hm P hp hq
    (highPencil g eH eV eW) (lowPencil g eH eU eZ)
    (highPencil_isHomogeneous g eH eV eW) (lowPencil_isHomogeneous g eH eU eZ)
    (highPencil_determinant g eH eV eW) (lowPencil_determinant g eH eU (by omega) eZ)
    (conjugateMap eZ eW g.L) (coordCentreLinear g eH eU eV) (coordCentreShift g eH eV)
    (actual_linear_pencil_compatibility g eH eU eV eW eZ) x₀ hx₀
    (actual_square_pencil_coverage g eH eV eW eZ hx)

end ActualMotion

end SemifieldMarkers.GeometricPencils
