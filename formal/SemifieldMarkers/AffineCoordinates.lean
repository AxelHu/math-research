import SemifieldMarkers.GeometricPencils

namespace SemifieldMarkers.AffineCoordinates

open Finset MvPolynomial
open scoped Classical BigOperators

variable {k : Type*} [Field k]

theorem degAtMostOne_expand {n : ℕ} (P : MvPolynomial (Fin n) k) (hP : P.totalDegree ≤ 1) :
    P = C (P.coeff 0)+∑ i, monomial (Finsupp.single i 1) (P.coeff (Finsupp.single i 1)) := by
  classical
  ext e
  rw [coeff_add,coeff_sum]
  by_cases he : e=0
  · subst e
    simp [coeff_monomial]
  · have he0 : e.degree ≠ 0 := fun h => he ((Finsupp.degree_eq_zero_iff e).mp h)
    rw [coeff_C,if_neg (fun h => he h.symm)]
    by_cases hd : e.degree=1
    · obtain ⟨j,hj⟩ : e ∈ Set.range (fun a : Fin n => Finsupp.single a 1) :=
        Finsupp.range_single_one.symm ▸ hd
      rw [← hj,zero_add]
      rw [sum_eq_single j]
      · rw [coeff_monomial,if_pos rfl]
      · intro i _ hi
        rw [coeff_monomial,if_neg (fun h => hi (Finsupp.single_left_injective (by decide : (1:ℕ) ≠ 0) h))]
      · simp
    · have hc : P.coeff e=0 := by
        by_contra hn
        have h := (le_totalDegree (mem_support_iff.mpr hn)).trans hP
        change e.degree ≤ 1 at h
        omega
      rw [hc,zero_add]
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [coeff_monomial,if_neg]
      intro heq
      apply hd
      rw [← heq]
      simp

noncomputable def linearOf {n : ℕ} (P : MvPolynomial (Fin n) k) : (Fin n → k) →ₗ[k] k :=
  ∑ i, P.coeff (Finsupp.single i 1) • LinearMap.proj i

theorem affine_eval {n : ℕ} (P : MvPolynomial (Fin n) k) (hP : P.totalDegree ≤ 1)
    (x : Fin n → k) : eval x P = P.coeff 0 + linearOf P x := by
  conv_lhs => rw [degAtMostOne_expand P hP]
  simp only [map_add,eval_C,map_sum,eval_monomial,linearOf,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem linearOf_ne_zero {n : ℕ} (P : MvPolynomial (Fin n) k)
    (hP : P.totalDegree ≤ 1) (hp : 0 < P.totalDegree) : linearOf P ≠ 0 := by
  intro h
  have hcoeff (i : Fin n) : P.coeff (Finsupp.single i 1) = 0 := by
    have hh := congrArg (fun f : (Fin n → k) →ₗ[k] k => f (Pi.single i 1)) h
    simpa [linearOf,Pi.single_apply] using hh
  have h0 := degAtMostOne_expand P hP
  simp only [hcoeff,monomial_zero,Finset.sum_const_zero,add_zero] at h0
  have hm := congrArg totalDegree h0
  rw [totalDegree_C] at hm
  omega

noncomputable def lastChartMap {n : ℕ}
    (L : (Fin (n+1) → k) →ₗ[k] k) (j : Fin (n+1)) :
    (Fin (n+1) → k) →ₗ[k] (Fin (n+1) → k) :=
  LinearMap.pi (fun i => if i=Fin.last n then L
    else LinearMap.proj (Equiv.swap j (Fin.last n) i))

theorem lastChartMap_last {n : ℕ} (L : (Fin (n+1) → k) →ₗ[k] k) (j : Fin (n+1))
    (x : Fin (n+1) → k) : lastChartMap L j x (Fin.last n)=L x := by
  simp [lastChartMap]

theorem lastChartMap_injective {n : ℕ} (L : (Fin (n+1) → k) →ₗ[k] k) (j : Fin (n+1))
    (hj : L (Pi.single j 1) ≠ 0) : Function.Injective (lastChartMap L j) := by
  classical
  rw [← LinearMap.ker_eq_bot]
  ext x
  simp only [LinearMap.mem_ker,Submodule.mem_bot]
  constructor
  · intro h
    have hx0 (i : Fin (n+1)) (hi : i≠j) : x i=0 := by
      let u := Equiv.swap j (Fin.last n) i
      have hu : u≠Fin.last n := by
        intro he
        exact hi ((Equiv.swap j (Fin.last n)).injective (he.trans (Equiv.swap_apply_left _ _).symm))
      have hc := congrFun h u
      rw [lastChartMap,LinearMap.pi_apply,if_neg hu,LinearMap.proj_apply,Pi.zero_apply] at hc
      simpa [u] using hc
    have hSplit : x = x j • Pi.single j 1 := by
      funext i
      by_cases hi : i=j
      · subst i
        simp
      · simp [hi,hx0 i hi]
    have hL : L x=0 := by
      have hc := congrFun h (Fin.last n)
      rwa [lastChartMap_last,Pi.zero_apply] at hc
    rw [hSplit,map_smul,smul_eq_mul] at hL
    have hj0 := (mul_eq_zero.mp hL).resolve_right hj
    rw [hSplit,hj0,zero_smul]
  · intro hx; rw [hx,map_zero]

theorem exists_lastChart {n : ℕ} (L : (Fin (n+1) → k) →ₗ[k] k) (hL : L≠0) :
    ∃ E : (Fin (n+1) → k) ≃ₗ[k] (Fin (n+1) → k), ∀ x, E x (Fin.last n) = L x := by
  obtain ⟨j,hj⟩ : ∃ j, L (Pi.single j 1)≠0 := by
    by_contra! hh
    apply hL
    apply LinearMap.ext
    intro x
    have h := congrArg L (GeometricPencils.sum_single_smul x)
    simp only [map_sum,map_smul,hh,smul_zero,sum_const_zero] at h
    exact h.symm
  exact ⟨LinearEquiv.ofInjectiveEndo _ (lastChartMap_injective L j hj),lastChartMap_last L j⟩


section ActualRectangular

open Module SemifieldMarkers.GeometricPencils SemifieldMarkers.FiniteGeometry

variable {U V Z W : Type*}
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Fintype k]

variable (g : Graphs k U V Z W) {r m n : ℕ}
variable (eH : g.H ≃ₗ[k] (Fin r → k)) (eU : U ≃ₗ[k] (Fin m → k))
variable (eV : V ≃ₗ[k] (Fin (n+1) → k)) (eW : W ≃ₗ[k] (Fin (n+1) → k))

noncomputable def coordLinearRhs (y : Fin m → k) : Fin (n+1) → MvPolynomial (Fin r) k :=
  affineInputPencil (eW.toLinearMap.comp
    (((g.L.comp (g.F.flip (eU.symm y))).comp g.H.subtype).comp eH.symm.toLinearMap))

omit [FiniteDimensional k U] [FiniteDimensional k Z] [Fintype k] in
theorem coord_linear_solves (x : Fin r → k) (hx : x≠0) (y : Fin m → k) :
    ((eval x).mapMatrix (highPencil g eH eV eW)).mulVec ((coordCentreLinear g eH eU eV x).mulVec y) =
      (fun i => eval x (coordLinearRhs g eH eU eW y i)) := by
  rw [coordCentreLinear_eq g eH eU eV x hx,highPencil_eval,eV.symm_apply_apply,
    coordLinearRhs,affineInputPencil_eval]
  exact congrArg eW (linearCentre_eq g (dirOf g eH x hx) (eU.symm y))

include eW in
/-- The actual rectangular movement lemma for every nonconstant
affine filter, not just filters given in an adapted basis. -/
theorem actual_rectangular_motion
    (hr : 0 < r) (hDim : n+1 < 2*r) (hCard : n+2 < Fintype.card k)
    (hProper : LinearMap.range g.L < ⊤)
    (hrm : finrank k V < finrank k g.H + finrank k U)
    (x₀ : Fin r → k) (hx₀ : x₀≠0)
    (P : MvPolynomial (Fin (n+1)) k) (hP : P.totalDegree ≤ 1)
    (hp : 0 < P.totalDegree) :
    ∃ y x, x≠0 ∧
      eval (coordCentreShift g eH eV x+(coordCentreLinear g eH eU eV x).mulVec y) P -
        eval (coordCentreShift g eH eV x) P ≠
      eval (coordCentreShift g eH eV x₀+(coordCentreLinear g eH eU eV x₀).mulVec y) P -
        eval (coordCentreShift g eH eV x₀) P := by
  let φ := linearOf P
  obtain ⟨E,hE⟩ := exists_lastChart φ (linearOf_ne_zero P hP hp)
  let D := eV.trans E
  let j := dirOf g eH x₀ hx₀
  obtain ⟨v,h,hv⟩ := geometry_linearCentre_moves g hProper hrm j
  have hx : eH h.val≠0 := fun he => h.property (eH.injective (he.trans eH.map_zero.symm))
  have hh : dirOf g eH (eH h.val) hx = h := Subtype.ext (eH.symm_apply_apply h.val)
  let A := coordCentreLinear g eH eU D
  have hA : ∃ y x, x≠0 ∧ (A x).mulVec y ≠ (A x₀).mulVec y := by
    refine ⟨eU v,eH h.val,hx,?_⟩
    change (A (eH h.val)).mulVec (eU v) ≠ (A x₀).mulVec (eU v)
    rw [coordCentreLinear_eq g eH eU D _ hx,coordCentreLinear_eq g eH eU D _ hx₀,
      eU.symm_apply_apply,hh]
    exact fun he => hv (D.injective he)
  obtain ⟨y,x,hx',hm⟩ := SemifieldMarkers.RectangularPencil.rectangular_movement hr hDim hCard
    (highPencil g eH D eW) (highPencil_isHomogeneous g eH D eW)
    (highPencil_determinant g eH D eW) x₀ hx₀ (coordLinearRhs g eH eU eW)
    (fun y i => affineInputPencil_degree _ _) (fun x y => (A x).mulVec y)
    (coord_linear_solves g eH eU D eW) hA
  refine ⟨y,x,hx',?_⟩
  have hVal (z : Fin r → k) (hz : z≠0) :
      eval (coordCentreShift g eH eV z + (coordCentreLinear g eH eU eV z).mulVec y) P -
        eval (coordCentreShift g eH eV z) P = (A z).mulVec y (Fin.last n) := by
    rw [affine_eval P hP,affine_eval P hP,map_add]
    rw [show (A z).mulVec y = E ((coordCentreLinear g eH eU eV z).mulVec y) by
      rw [coordCentreLinear_eq g eH eU D _ hz,coordCentreLinear_eq g eH eU eV _ hz]
      rfl,hE]
    unfold φ
    ring
  rw [hVal x hx',hVal x₀ hx₀]
  exact hm

end ActualRectangular

end SemifieldMarkers.AffineCoordinates
