import SemifieldMarkers.ElementaryClosing
import SemifieldMarkers.AffineCoordinates
import SemifieldMarkers.GeometricPencils
import SemifieldMarkers.PencilMixing
import SemifieldMarkers.PrimeChart
import SemifieldMarkers.FilterReduction

namespace SemifieldMarkers.GraphAssembly

open Finset Module MvPolynomial
open SemifieldMarkers.FiniteGeometry SemifieldMarkers.GeometricPencils
open SemifieldMarkers.FourierMixing SemifieldMarkers.TraceCharacter
open scoped BigOperators Classical

variable {k U V Z W : Type*} [Field k] [Fintype k]
  [AddCommGroup U] [Module k U] [Fintype U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W] [FiniteDimensional k W]

variable (g : Graphs k U V Z W)
variable {p a b t s q r m n : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]
variable [Module (ZMod p) V] [IsScalarTower (ZMod p) k V]
variable (cfg : Marking (k := k) (U := U) (V := V) p a b t s q)
variable (eH : g.H ≃ₗ[k] (Fin r → k)) (eU : U ≃ₗ[k] (Fin (m+1) → k))
variable (eV : V ≃ₗ[k] (Fin (n+1) → k)) (eW : W ≃ₗ[k] (Fin (n+1) → k))

noncomputable def directionEquiv : NZDir g.H ≃ PencilMixing.Directions r k where
  toFun h := ⟨eH h.val,fun he => h.property (eH.injective (he.trans eH.map_zero.symm))⟩
  invFun x := dirOf g eH x.val x.property
  left_inv h := Subtype.ext (eH.symm_apply_apply h.val)
  right_inv x := Subtype.ext (eH.apply_symm_apply x.val)

omit [Fintype U] [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
  [Fintype k] in
noncomputable def markingFromTrace {t' : ℕ}
    (tr : k →ₗ[ZMod p] ZMod p) (P : Fin t' → MvPolynomial (Fin (n+1)) k)
    (I : Set (Fin t' → ZMod p)) : Marking p a b t' s q (k := k) (U := U) (V := V) :=
  { scalar := cfg.scalar, upper := cfg.upper, keepLow := cfg.keepLow, lowLabels := cfg.lowLabels
    keepHigh := I, Psi := cfg.Psi
    Theta i := PrimeChart.traceOnPrimeChart tr
      ((eV.toLinearMap.restrictScalars (ZMod p)).comp cfg.upper.toLinearMap) (P i) }

omit [Fintype U] [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
  [Fintype k] [AddCommGroup U] [Module k U] in
theorem markingFromTrace_filter {t' : ℕ}
    (tr : k →ₗ[ZMod p] ZMod p) (P : Fin t' → MvPolynomial (Fin (n+1)) k)
    (I : Set (Fin t' → ZMod p)) (v : V) :
    filterOf (markingFromTrace cfg eV tr P I) v = fun i => tr (eval (eV v) (P i)) := by
  funext i
  change eval (cfg.upper.symm v) (PrimeChart.traceOnPrimeChart tr _ (P i)) = _
  rw [PrimeChart.traceOnPrimeChart_eval]
  change tr (eval (eV (cfg.upper (cfg.upper.symm v))) (P i)) = _
  rw [cfg.upper.apply_symm_apply]

omit [Fintype k] [Fintype U] [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W] in
theorem common_preserved {t' : ℕ}
    (tr : k →ₗ[ZMod p] ZMod p) (P : Fin t' → MvPolynomial (Fin (n+1)) k)
    (I : Set (Fin t' → ZMod p))
    (h : ∀ v, filterOf cfg v ∈ cfg.keepHigh ↔ (fun i => tr (eval (eV v) (P i))) ∈ I) :
    Common g cfg = Common g (markingFromTrace cfg eV tr P I) := by
  ext z
  unfold Common
  simp only [Set.mem_setOf_eq,markingFromTrace_filter,h]
  rfl

include eW in
omit [FiniteDimensional k U] [IsScalarTower (ZMod p) k V] in
theorem original_trace_bounds {d : ℕ} (hr : 0 < r) (hq : d < Fintype.card k)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ d → (i:k)≠0)
    (tr : k →ₗ[ZMod p] ZMod p) (htr : Function.Surjective tr)
    (P : Fin t → MvPolynomial (Fin (n+1)) k) (hP : ∀ i, (P i).totalDegree ≤ d)
    (hFilter : ∀ v, filterOf cfg v = (fun i => tr (eval (eV v) (P i))))
    (hMotion : ∀ a : Fin t → ZMod p, a ≠ 0 → ∃ y x₁ x₂, x₁≠0 ∧ x₂≠0 ∧
      eval (coordCentreShift g eH eV x₁ + (coordCentreLinear g eH eU eV x₁).mulVec y)
        (polyCombination a P) - eval (coordCentreShift g eH eV x₁) (polyCombination a P) ≠
      eval (coordCentreShift g eH eV x₂ + (coordCentreLinear g eH eU eV x₂).mulVec y)
        (polyCombination a P) - eval (coordCentreShift g eH eV x₂) (polyCombination a P))
    (χ : AddChar (Fin t → ZMod p) ℂ) (hχ : χ≠0) :
    ∃ bad : NZDir g.H → Finset (NZDir g.H),
      (∀ j, (bad j).card ≤ d*(n+1)*Fintype.card k^(r-1)) ∧
      (∀ i j, i ∉ bad j →
        ‖corr (fullFilter g cfg) χ i j‖ ≤ (Fintype.card U : ℝ)*
          (2*(Fintype.card k : ℝ)^(-min (1/2:ℝ) (1/(2:ℝ)^(d-1))))) := by
  classical
  let E := directionEquiv g eH
  let A := coordCentreLinear g eH eU eV
  let B := coordCentreShift g eH eV
  obtain ⟨bad,hbad,hcorr⟩ := PencilMixing.nontrivial_character_bounds hr (Nat.succ_pos m) hq hchar
    tr htr P hP A B (highPencil g eH eV eW) (coordRightHandSide g eH eU eW)
    (fun i j => (highPencil_isHomogeneous g eH eV eW i j).totalDegree_le)
    (coordRhs_degree g eH eU eW)
    (fun x hx h => hx ((highPencil_determinant g eH eV eW x).1 h))
    (actual_pencil_solves g eH eU eV eW) hMotion χ hχ
  let T := PencilMixing.filterTrace tr P (fun x : PencilMixing.Directions r k => A x.val)
    (fun x : PencilMixing.Directions r k => B x.val)
  let bad' (x : NZDir g.H) := (bad (E x)).map E.symm.toEmbedding
  refine ⟨bad',fun j => by simpa only [bad',card_map] using hbad (E j),?_⟩
  intro i j hi
  have hnot : E i ∉ bad (E j) := fun h => hi (Finset.mem_map.mpr ⟨E i,h,E.symm_apply_apply i⟩)
  have hT (y : Fin (m+1) → k) (h : NZDir g.H) :
      T y (E h) = fullFilter g cfg (eU.symm y) h := by
    change (fun i => tr (eval (B (eH h.val)+(A (eH h.val)).mulVec y) (P i))) = _
    have hh : eH h.val≠0 := (E h).property
    change (fun i => tr (eval (coordCentreShift g eH eV (eH h.val)+
      (coordCentreLinear g eH eU eV (eH h.val)).mulVec y) (P i))) = _
    rw [coordCentre_eq g eH eU eV _ hh,fullFilter,hFilter]
    have hDir : dirOf g eH (eH h.val) hh = h := E.symm_apply_apply h
    rw [hDir]
  have hCorr : corr T χ (E i) (E j) = corr (fullFilter g cfg) χ i j := by
    unfold corr
    simp_rw [hT]
    exact Equiv.sum_comp eU.symm.toEquiv (fun y => χ (fullFilter g cfg y i-fullFilter g cfg y j))
  rw [← hCorr]
  have hcard := Fintype.card_congr eU.toEquiv
  simpa only [← hcard] using hcorr (E i) (E j) hnot


include eW in
omit [FiniteDimensional k U] in
theorem finite_graph_with_movement [Finite V] [Finite W]
    [Nonempty (FiniteGeometry.Directions g.H)]
    {u : ℕ} (d : ℕ)
    (hTheta : ∀ i, (cfg.Theta i).totalDegree ≤ d)
    (hPsi : ∀ i, (cfg.Psi i).totalDegree ≤ d) (hu : 1 ≤ u) (hub : u ≤ b)
    (hr : 0 < r) (hq : d < Fintype.card k)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ d → (i:k)≠0)
    (tr : k →ₗ[ZMod p] ZMod p) (htr : Function.Surjective tr)
    (P : Fin t → MvPolynomial (Fin (n+1)) k) (hP : ∀ i, (P i).totalDegree ≤ d)
    (hFilter : ∀ v, filterOf cfg v = (fun i => tr (eval (eV v) (P i))))
    (hMotion : ∀ a : Fin t → ZMod p, a ≠ 0 → ∃ y x₁ x₂, x₁≠0 ∧ x₂≠0 ∧
      eval (coordCentreShift g eH eV x₁ + (coordCentreLinear g eH eU eV x₁).mulVec y)
        (polyCombination a P) - eval (coordCentreShift g eH eV x₁) (polyCombination a P) ≠
      eval (coordCentreShift g eH eV x₂ + (coordCentreLinear g eH eU eV x₂).mulVec y)
        (polyCombination a P) - eval (coordCentreShift g eH eV x₂) (polyCombination a P)) :
    let α := (Nat.card cfg.keepLow : ℝ)/(Nat.card U : ℝ)
    let β := (Nat.card cfg.keepHigh : ℝ)/(p:ℝ)^t
    let K : ℝ := (d*(n+1)*Fintype.card k^(r-1) : ℕ)
    let η := 2*(Fintype.card k : ℝ)^(-min (1/2:ℝ) (1/(2:ℝ)^(d-1)))
    let ε := K/(Nat.card (NZDir g.H) : ℝ)+η
    ((Nat.card g.H : ℝ)-1)*(Nat.card U : ℝ)/((p:ℝ)^u-1) *
      (α*β - Real.sqrt (α*β*(p:ℝ)^t*ε) - (q:ℝ) *
        ((SemifieldMarkers.Progressions.progressionCap p u (d*(2*t+s)) : ℝ)/(p:ℝ)^u)) ≤
        (Nat.card (Common g cfg) : ℝ) := by
  classical
  dsimp only
  let H := NZDir g.H
  let K : ℝ := (d*(n+1)*Fintype.card k^(r-1) : ℕ)
  let η := 2*(Fintype.card k : ℝ)^(-min (1/2:ℝ) (1/(2:ℝ)^(d-1)))
  have hχ (χ : AddChar (Fin t → ZMod p) ℂ) (hχ : χ≠0) := original_trace_bounds
    g cfg eH eU eV eW hr hq hchar tr htr P hP hFilter hMotion χ hχ
  let bad (χ : AddChar (Fin t → ZMod p) ℂ) : H → Finset H :=
    if h : χ ≠ 0 then (hχ χ h).choose else fun _ => ∅
  have hCoun (χ) (hn : χ≠0) (j : H) : ((bad χ j).card : ℝ) ≤ K := by
    unfold bad
    rw [dif_pos hn]
    change (_ : ℝ) ≤ ((d*(n+1)*Fintype.card k^(r-1) : ℕ) : ℝ)
    exact_mod_cast ((hχ χ hn).choose_spec.1 j)
  have hCorr (χ) (hn : χ≠0) (i j : H) (hij : i∉bad χ j) :
      ‖corr (fullFilter g cfg) χ i j‖ ≤ (Fintype.card U : ℝ)*η := by
    dsimp only [bad] at hij
    rw [dif_pos hn] at hij
    exact (hχ χ hn).choose_spec.2 i j hij
  exact finite_graph_bound_of_pair_correlations g cfg d hTheta hPsi hu hub
    bad K η (Nat.cast_nonneg _) (by positivity) hCoun hCorr


omit [Fintype k] [Fintype U] [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
  [IsScalarTower (ZMod p) k V] in
noncomputable def lowerBound (d u : ℕ) (K η : ℝ) : ℝ :=
  let α := (Nat.card cfg.keepLow : ℝ)/(Nat.card U : ℝ)
  let β := (Nat.card cfg.keepHigh : ℝ)/(p:ℝ)^t
  let ε := K/(Nat.card (NZDir g.H) : ℝ)+η
  ((Nat.card g.H : ℝ)-1)*(Nat.card U : ℝ)/((p:ℝ)^u-1) *
    (α*β - Real.sqrt (α*β*(p:ℝ)^t*ε) - (q:ℝ) *
      ((SemifieldMarkers.Progressions.progressionCap p u (d*(2*t+s)) : ℝ)/(p:ℝ)^u))

include eH eU eW in
theorem finite_square_original_filter [Finite V] [Finite W] [Nonempty (FiniteGeometry.Directions g.H)]
    {u : ℕ} (d : ℕ)
    (hPsi : ∀ i, (cfg.Psi i).totalDegree ≤ d) (hu : 1 ≤ u) (hub : u ≤ b)
    (eZ : Z ≃ₗ[k] (Fin (m+1) → k))
    (hr : 0 < r) (hn : n+1 < 2*r) (hm : m < n)
    (hCover : finrank k W < finrank k g.H + finrank k (LinearMap.range g.L))
    (x₀ : Fin r → k) (hx₀ : x₀≠0)
    (hq : d < Fintype.card k) (hq' : d*(n+1+(m+1)) < Fintype.card k)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ d → (i:k)≠0)
    (tr : k →ₗ[ZMod p] ZMod p) (htr : Function.Surjective tr)
    (P : Fin t → MvPolynomial (Fin (n+1)) k) (hP : ∀ i, (P i).totalDegree ≤ d)
    (hFilter : ∀ v, filterOf cfg v = (fun i => tr (eval (eV v) (P i)))) :
    ∃ t' : ℕ, t'≤t ∧ ∃ cfg' : Marking (k := k) (U := U) (V := V) p a b t' s q,
      cfg'.keepLow=cfg.keepLow ∧
      (∀ v, filterOf cfg v ∈ cfg.keepHigh ↔ filterOf cfg' v ∈ cfg'.keepHigh) ∧
      lowerBound g cfg' d u (d*(n+1)*Fintype.card k^(r-1) : ℕ)
        (2*(Fintype.card k : ℝ)^(-min (1/2:ℝ) (1/(2:ℝ)^(d-1)))) ≤
          (Nat.card (Common g cfg) : ℝ) := by
  classical
  obtain ⟨t',ht',Q,J,hQ,hNonconst,hKeep⟩ :=
    SemifieldMarkers.FilterReduction.reduce_trace_filter tr P hP cfg.keepHigh
  let cfg' := markingFromTrace cfg eV tr Q J
  have hKeep' (v : V) : filterOf cfg v ∈ cfg.keepHigh ↔ filterOf cfg' v ∈ cfg'.keepHigh := by
    rw [hFilter,show filterOf cfg' v = _ from markingFromTrace_filter cfg eV tr Q J v]
    exact hKeep (eV v)
  refine ⟨t',ht',cfg',rfl,hKeep',?_⟩
  have hSame : Common g cfg = Common g cfg' :=
    common_preserved g cfg eV tr Q J (fun v => (hKeep' v).trans (by
      rw [show filterOf cfg' v = _ from markingFromTrace_filter cfg eV tr Q J v]; rfl))
  have hPhi : ∀ i, (cfg'.Theta i).totalDegree ≤ d :=
    fun i => (SemifieldMarkers.PrimeChart.traceOnPrimeChart_degree _ _ _).trans (hQ i)
  have hMotion (a : Fin t' → ZMod p) (ha : a≠0) :=
    actual_square_motion g eH eU eV eW eZ hr hn hm hCover x₀ hx₀
      (polyCombination a Q) (hNonconst a ha)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (polyCombination_degree a Q hQ)) hq')
  rw [hSame]
  exact finite_graph_with_movement g cfg' eH eU eV eW d hPhi hPsi hu hub hr hq hchar
    tr htr Q hQ (markingFromTrace_filter cfg eV tr Q J) hMotion


omit [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W] [IsScalarTower (ZMod p) k V] in
include eH in
omit [Fintype U] in
theorem nonzero_direction_card : Nat.card (NZDir g.H) = Fintype.card k ^ r-1 := by
  classical
  rw [Nat.card_congr (directionEquiv g eH)]
  rw [← Fintype.card_eq_nat_card]
  change Fintype.card {x : Fin r → k // ¬x=0} = _
  rw [Fintype.card_subtype_compl]
  simp

omit [Fintype k] [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
  [IsScalarTower (ZMod p) k V] in
theorem lowerBound_positive_of_density {d u : ℕ}
    (hH : 1 < Nat.card g.H) (hu : 1 ≤ u) (K η : ℝ)
    (hDensity :
      let α := (Nat.card cfg.keepLow : ℝ)/(Nat.card U : ℝ)
      let β := (Nat.card cfg.keepHigh : ℝ)/(p:ℝ)^t
      let ε := K/(Nat.card (NZDir g.H) : ℝ)+η
      0 < α*β - Real.sqrt (α*β*(p:ℝ)^t*ε) - (q:ℝ) *
        ((SemifieldMarkers.Progressions.progressionCap p u (d*(2*t+s)) : ℝ)/(p:ℝ)^u)) :
    0 < lowerBound g cfg d u K η := by
  have hp : (1:ℝ) < (p:ℝ) := by exact_mod_cast Fact.out (p := p.Prime) |>.one_lt
  have hH' : (0:ℝ) < (Nat.card g.H:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hH)
  have hU : (0:ℝ) < (Nat.card U:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hp' : (0:ℝ) < (p:ℝ)^u-1 := sub_pos.mpr (one_lt_pow₀ hp (by omega))
  exact mul_pos (div_pos (mul_pos hH' hU) hp') hDensity

omit [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
  [IsScalarTower (ZMod p) k V] in
include cfg in
omit [AddCommGroup U] [Module k U] [Fintype U] [Module k V] in
theorem scalar_card : Fintype.card k = p^b := by
  rw [← Fintype.card_congr cfg.scalar.toEquiv]
  exact SemifieldMarkers.Progressions.vec_card

omit [Fintype k] [Fintype U] [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
  [IsScalarTower (ZMod p) k V] [AddCommGroup U] [Module k U] [Module k V] in
theorem keepHigh_nonempty_if_vertex_kept (h : ∃ v, filterOf cfg v ∈ cfg.keepHigh) :
    0 < Nat.card cfg.keepHigh := by
  obtain ⟨v,hv⟩ := h
  letI : Nonempty cfg.keepHigh := ⟨⟨filterOf cfg v,hv⟩⟩
  exact Nat.card_pos

include eH eU eW in
theorem finite_linear_original_filter [Finite V] [Finite W] [Nonempty (FiniteGeometry.Directions g.H)]
    {u : ℕ} (d : ℕ)
    (hPsi : ∀ i, (cfg.Psi i).totalDegree ≤ d) (hu : 1 ≤ u) (hub : u ≤ b)
    (hd : 1 ≤ d) [FiniteDimensional k Z]
    (hr : 0 < r) (hn : n+1 < 2*r)
    (hProper : LinearMap.range g.L < ⊤)
    (hRange : finrank k V < finrank k g.H + finrank k U)
    (x₀ : Fin r → k) (hx₀ : x₀≠0)
    (hq : d < Fintype.card k) (hq' : n+2 < Fintype.card k)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ d → (i:k)≠0)
    (tr : k →ₗ[ZMod p] ZMod p) (htr : Function.Surjective tr)
    (P : Fin t → MvPolynomial (Fin (n+1)) k) (hP : ∀ i, (P i).totalDegree ≤ 1)
    (hFilter : ∀ v, filterOf cfg v = (fun i => tr (eval (eV v) (P i)))) :
    ∃ t' : ℕ, t'≤t ∧ ∃ cfg' : Marking (k := k) (U := U) (V := V) p a b t' s q,
      cfg'.keepLow=cfg.keepLow ∧
      (∀ v, filterOf cfg v ∈ cfg.keepHigh ↔ filterOf cfg' v ∈ cfg'.keepHigh) ∧
      lowerBound g cfg' d u (d*(n+1)*Fintype.card k^(r-1) : ℕ)
        (2*(Fintype.card k : ℝ)^(-min (1/2:ℝ) (1/(2:ℝ)^(d-1)))) ≤
          (Nat.card (Common g cfg) : ℝ) := by
  classical
  obtain ⟨t',ht',Q,J,hQ,hNonconst,hKeep⟩ :=
    SemifieldMarkers.FilterReduction.reduce_trace_filter tr P hP cfg.keepHigh
  let cfg' := markingFromTrace cfg eV tr Q J
  have hKeep' (v : V) : filterOf cfg v ∈ cfg.keepHigh ↔ filterOf cfg' v ∈ cfg'.keepHigh := by
    rw [hFilter,show filterOf cfg' v = _ from markingFromTrace_filter cfg eV tr Q J v]
    exact hKeep (eV v)
  refine ⟨t',ht',cfg',rfl,hKeep',?_⟩
  have hSame : Common g cfg = Common g cfg' :=
    common_preserved g cfg eV tr Q J (fun v => (hKeep' v).trans (by
      rw [show filterOf cfg' v = _ from markingFromTrace_filter cfg eV tr Q J v]; rfl))
  have hQd (i) := (hQ i).trans hd
  have hPhi : ∀ i, (cfg'.Theta i).totalDegree ≤ d :=
    fun i => (SemifieldMarkers.PrimeChart.traceOnPrimeChart_degree _ _ _).trans (hQd i)
  have hMotion (a : Fin t' → ZMod p) (ha : a≠0) :=
    SemifieldMarkers.AffineCoordinates.actual_rectangular_motion g eH eU eV eW hr hn hq'
      hProper hRange x₀ hx₀ (polyCombination a Q) (polyCombination_degree a Q hQ) (hNonconst a ha)
  rw [hSame]
  exact finite_graph_with_movement g cfg' eH eU eV eW d hPhi hPsi hu hub hr hq hchar
    tr htr Q hQd (markingFromTrace_filter cfg eV tr Q J) (fun a ha => by
      obtain ⟨y,x,hx,hm⟩ := hMotion a ha
      exact ⟨y,x,x₀,hx,hx₀,hm⟩)




/-- The uniform scalar threshold, as proved independently of the
specific field, graph, or choice of polynomial filters. -/
def scalarThreshold (p d b : ℕ) (c : ℝ) : Prop :=
  ∀ t s L n r B : ℕ, 0 < r → 1 ≤ B →
    (t:ℝ)+s ≤ c*b → (L:ℝ) ≤ ((p:ℝ)^b)^c → (n:ℝ) ≤ ((p:ℝ)^b)^c →
    ∀ α : ℝ, ((p:ℝ)^b)^(-c) ≤ α →
    let Q := (p:ℝ)^b
    let β := (B:ℝ)/(p:ℝ)^t
    let η := min (1/2:ℝ) (1/(2:ℝ)^(d-1))
    let ε := (d:ℝ)*n*Q^(r-1)/(Q^r-1) + 2*Q^(-η)
    let τ := (SemifieldMarkers.Progressions.progressionCap p b (d*(2*t+s)) : ℝ)/Q
    0 < α*β - Real.sqrt (α*β*(p:ℝ)^t*ε) - (L:ℝ)*τ

theorem eventually_scalarThreshold (p d : ℕ) (hp : 1 < p) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in Filter.atTop, scalarThreshold p d b c :=
  SemifieldMarkers.ElementaryEndgame.manuscript_elementary_eventually_positive p d hp hd

include eH in
omit [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W] [IsScalarTower (ZMod p) k V] in
/-- Close the passage from either finite proof branch to existence of
an original common difference at the uniform large-field threshold. -/
theorem positive_at_threshold [Finite V] [Finite W]
    {d : ℕ} {c : ℝ} (hr : 0 < r) (hb : 1 ≤ b) (hH : 1 < Nat.card g.H)
    (hThreshold : scalarThreshold p d b c)
    (hbudget : (t:ℝ)+s ≤ c*b) (hlabels : (q:ℝ) ≤ ((p:ℝ)^b)^c)
    (hdim : ((n+1 : ℕ):ℝ) ≤ ((p:ℝ)^b)^c)
    (hα : ((p:ℝ)^b)^(-c) ≤ (Nat.card cfg.keepLow : ℝ)/(Nat.card U : ℝ))
    (hHas : ∃ v, filterOf cfg v ∈ cfg.keepHigh)
    (hFinite : ∃ t' : ℕ, t'≤t ∧ ∃ cfg' : Marking (k := k) (U := U) (V := V) p a b t' s q,
      cfg'.keepLow=cfg.keepLow ∧
      (∀ v, filterOf cfg v ∈ cfg.keepHigh ↔ filterOf cfg' v ∈ cfg'.keepHigh) ∧
      lowerBound g cfg' d b (d*(n+1)*Fintype.card k^(r-1) : ℕ)
        (2*(Fintype.card k : ℝ)^(-min (1/2:ℝ) (1/(2:ℝ)^(d-1)))) ≤
          (Nat.card (Common g cfg) : ℝ)) :
    0 < Nat.card (Common g cfg) := by
  obtain ⟨t',ht',cfg',hLow,hKeep,hCount⟩ := hFinite
  have hKeepNonempty : 1 ≤ Nat.card cfg'.keepHigh := by
    obtain ⟨v,hv⟩ := hHas
    exact keepHigh_nonempty_if_vertex_kept cfg' ⟨v,(hKeep v).1 hv⟩
  have hBudget' : (t':ℝ)+s ≤ c*b := by
    calc
      (t':ℝ) + (s:ℝ) ≤ (t:ℝ) + (s:ℝ) := add_le_add (Nat.cast_le.mpr ht') le_rfl
      _ ≤ _ := hbudget
  let α := (Nat.card cfg'.keepLow : ℝ)/(Nat.card U : ℝ)
  have hAlpha : ((p:ℝ)^b)^(-c) ≤ α := by simpa only [α,hLow] using hα
  have h := hThreshold t' s q (n+1) r (Nat.card cfg'.keepHigh) hr hKeepNonempty hBudget' hlabels hdim α hAlpha
  have hField := scalar_card cfg
  have hDir := nonzero_direction_card g eH
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hsub : 1 ≤ (p^b)^r := one_le_pow₀ (one_le_pow₀ hp)
  let K : ℝ := (d*(n+1)*Fintype.card k^(r-1) : ℕ)
  let η := 2*(Fintype.card k : ℝ)^(-min (1/2:ℝ) (1/(2:ℝ)^(d-1)))
  have hBound : 0 < lowerBound g cfg' d b K η := by
    apply lowerBound_positive_of_density g cfg' hH hb
    dsimp only [K,η]
    rw [hDir,hField,Nat.cast_sub hsub]
    push_cast at h ⊢
    simpa only [mul_div_assoc,α] using h
  exact_mod_cast (hBound.trans_le hCount)

end SemifieldMarkers.GraphAssembly
