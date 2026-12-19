import SemifieldMarkers.GraphUniform
import SemifieldMarkers.GraphProportion

namespace SemifieldMarkers.GraphUniform

open Filter MvPolynomial Module
open SemifieldMarkers.FiniteGeometry SemifieldMarkers.GeometricPencils
open SemifieldMarkers.GraphAssembly SemifieldMarkers.TraceCharacter
open scoped Classical

section Graph
variable {k U V Z W : Type*} [Field k] [Fintype k]
  [AddCommGroup U] [Module k U] [Fintype U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [Finite V] [FiniteDimensional k V]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
  [AddCommGroup W] [Module k W] [Finite W] [FiniteDimensional k W]
variable (g : Graphs k U V Z W)
variable {p a b t s q r m n l : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] [CharP k p]
variable [FiniteDimensional (ZMod p) k] [Module (ZMod p) V] [IsScalarTower (ZMod p) k V]
variable (cfg : Marking (k := k) (U := U) (V := V) p a b t s q)
variable (eH : g.H ≃ₗ[k] (Fin r → k)) (eU : U ≃ₗ[k] (Fin (m+1) → k))
variable (eV : V ≃ₗ[k] (Fin (n+1) → k)) (eW : W ≃ₗ[k] (Fin (n+1) → k))
variable (eZ : Z ≃ₗ[k] (Fin l → k))

include eH eU eW eZ in
/-- The main existence conclusion of the paper for either the
square case or arbitrary affine-linear filters. The uniform
predicate Ready holds eventually by eventually_ready. -/
theorem main_finite_bound {d u : ℕ} {c : ℝ}
    (hReady : Ready p d b c)
    (hd : 1 ≤ d) (hdp : d < p) (hu : 1 ≤ u) (hub : u ≤ b)
    (hr : 0 < r) (hn : n+1 < 2*r) (hrm : r ≤ m+1) (hml : m+1 ≤ l) (hln : l < n+1)
    (hSize : ((n+1 : ℕ):ℝ) ≤ ((p:ℝ)^b)^c)
    (hPsi : ∀ i, (cfg.Psi i).totalDegree≤d)
    (P : Fin t → MvPolynomial (Fin (n+1)) k) (hP : ∀ i, (P i).totalDegree≤d)
    (hFilter : ∀ v, filterOf cfg v = fun i => Algebra.trace (ZMod p) k (eval (eV v) (P i)))
    (hCase : l=m+1 ∨ ∀ i, (P i).totalDegree≤1) :
    ∃ t' : ℕ, t'≤t ∧ ∃ cfg' : Marking (k := k) (U := U) (V := V) p a b t' s q,
      cfg'.keepLow=cfg.keepLow ∧
      (∀ v, filterOf cfg v ∈ cfg.keepHigh ↔ filterOf cfg' v ∈ cfg'.keepHigh) ∧
      lowerBound g cfg' d u (d*(n+1)*Fintype.card k^(r-1) : ℕ)
        (2*(Fintype.card k : ℝ)^(-min (1/2:ℝ) (1/(2:ℝ)^(d-1)))) ≤
          (Nat.card (Common g cfg) : ℝ) := by
  classical
  let x₀ : Fin r → k := fun _ => 1
  have hx₀ : x₀≠0 := by
    intro h
    exact one_ne_zero (congrFun h ⟨0,hr⟩)
  let h₀ := dirOf g eH x₀ hx₀
  letI : Nonempty (FiniteGeometry.Directions g.H) :=
    ⟨Projectivization.mk k h₀.val h₀.property⟩
  have hV : finrank k V = n+1 := eV.finrank_eq.trans (by simp)
  have hW : finrank k W = n+1 := hV ▸ g.hdim.symm
  have hRankH : finrank k g.H = r := eH.finrank_eq.trans (by simp)
  have hU : finrank k U = m+1 := eU.finrank_eq.trans (by simp)
  have hZ : finrank k Z = l := eZ.finrank_eq.trans (by simp)
  have hL : finrank k (LinearMap.range g.L)=l :=
    (LinearEquiv.ofInjective g.L g.hL).finrank_eq.symm.trans hZ
  have hField := scalar_card cfg
  obtain ⟨hCardD,hCardN,hCardMul⟩ := hReady.fields (n+1) (by omega) hSize
  have hqD : d < Fintype.card k := by rw [hField]; exact_mod_cast hCardD
  have hqN : n+2 < Fintype.card k := by rw [hField]; exact_mod_cast hCardN
  have hqMul : d*(n+1+(m+1)) < Fintype.card k := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : n+1+(m+1) ≤ 2*(n+1)))
    rw [hField]
    exact_mod_cast hCardMul
  have hchar (i : ℕ) (hi : 0 < i) (hid : i ≤ d) : (i:k)≠0 := by
    intro he
    exact (not_le_of_gt (lt_of_le_of_lt hid hdp)) (Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff k p i).mp he))
  let tr := Algebra.trace (ZMod p) k
  have ht : Function.Surjective tr := actual_trace_surj
  rcases hCase with he|hAff
  · have hCover : finrank k W < finrank k g.H + finrank k (LinearMap.range g.L) := by
      rw [hW,hRankH,hL]
      omega
    cases he
    exact finite_square_original_filter g cfg eH eU eV eW d hPsi hu hub
      eZ hr hn (by omega) hCover x₀ hx₀ hqD hqMul hchar tr ht P hP hFilter
  · have hProper : LinearMap.range g.L < ⊤ :=
      Submodule.lt_top_of_finrank_lt_finrank (by rw [hL,hW]; exact hln)
    have hRange : finrank k V < finrank k g.H + finrank k U := by
      rw [hV,hRankH,hU]
      omega
    exact finite_linear_original_filter g cfg eH eU eV eW d hPsi hu hub
      hd hr hn hProper hRange x₀ hx₀ hqD hqN hchar tr ht P hAff hFilter


include eH eU eW eZ in
theorem main_fixed_budget {d u L : ℕ} {c α₀ : ℝ}
    (hReady : Ready p d b c)
    (hBudget : SemifieldMarkers.GraphProportion.BudgetReady p d t s L u
      (α₀/(p:ℝ)^t) c (Fintype.card k))
    (hd : 1 ≤ d) (hdp : d < p) (hu : 1 ≤ u) (hub : u ≤ b)
    (hr : 0 < r) (hn : n+1 < 2*r) (hrm : r ≤ m+1) (hml : m+1 ≤ l) (hln : l < n+1)
    (hSize : ((n+1 : ℕ):ℝ) ≤ ((p:ℝ)^b)^c) (hLabels : q ≤ L)
    (hα₀ : 0 < α₀) (hDensity : α₀ ≤ (Nat.card cfg.keepLow : ℝ)/(Nat.card U : ℝ))
    (hHas : ∃ v, filterOf cfg v ∈ cfg.keepHigh)
    (hPsi : ∀ i, (cfg.Psi i).totalDegree≤d)
    (P : Fin t → MvPolynomial (Fin (n+1)) k) (hP : ∀ i, (P i).totalDegree≤d)
    (hFilter : ∀ v, filterOf cfg v = fun i => Algebra.trace (ZMod p) k (eval (eV v) (P i)))
    (hCase : l=m+1 ∨ ∀ i, (P i).totalDegree≤1) :
    ((α₀/(p:ℝ)^t) / (6*((p:ℝ)^u-1)))*(Fintype.card k:ℝ)^(r+(m+1)) ≤
      (Nat.card (Common g cfg) : ℝ) := by
  have hSize' : ((n+1 : ℕ):ℝ) ≤ (Fintype.card k : ℝ)^c := by
    simpa only [scalar_card cfg,Nat.cast_pow] using hSize
  have hFinite := main_finite_bound g cfg eH eU eV eW eZ hReady hd hdp hu hub hr hn hrm hml hln hSize hPsi P hP hFilter hCase
  exact SemifieldMarkers.GraphProportion.fixed_budget_proportion (n := n+1) g cfg eH eU hr hu
    hα₀ hSize' hLabels hDensity hHas hBudget hFinite


end Graph

/-- With fixed p, d, t, s, label budget and positive lower density,
one step dimension and one strictly positive proportion work for
every sufficiently large extension degree. -/
theorem eventually_fixed_package (p d t s L : ℕ) (hp : 1 < p) (hd : 1 ≤ d)
    (α₀ : ℝ) (hα₀ : 0 < α₀) :
    ∃ (c : ℝ) (u : ℕ) (γ : ℝ), 0 < c ∧ 1 ≤ u ∧ 0 < γ ∧
      γ = (α₀/(p:ℝ)^t)/(6*((p:ℝ)^u-1)) ∧
      ∀ᶠ b : ℕ in atTop, u ≤ b ∧ Ready p d b c ∧
        SemifieldMarkers.GraphProportion.BudgetReady p d t s L u (α₀/(p:ℝ)^t) c ((p:ℝ)^b) := by
  obtain ⟨C,hC,hReady⟩ := eventually_ready p d hp hd
  let c := min C (1/4:ℝ)
  have hc : 0 < c := lt_min hC (by norm_num)
  have hC' : c ≤ C := min_le_left _ _
  have hc' : c ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp'
  have hρ : 0 < α₀/(p:ℝ)^t := div_pos hα₀ (pow_pos hp0 _)
  obtain ⟨u,hu,hBudget⟩ :=
    SemifieldMarkers.GraphProportion.eventually_budgetReady p d t s L hp hd (α₀/(p:ℝ)^t) c hρ hc'
  have hDen : 0 < (p:ℝ)^u-1 := sub_pos.mpr (one_lt_pow₀ hp' (by omega))
  have hPow := tendsto_pow_atTop_atTop_of_one_lt hp'
  refine ⟨c,u,_,hc,hu,div_pos hρ (mul_pos (by norm_num) hDen),rfl,?_⟩
  filter_upwards [eventually_ge_atTop u,hReady,hPow.eventually hBudget] with b hb hReady' hBudget'
  refine ⟨hb,⟨scalarThreshold_mono hp.le hC' hReady'.positive,?_⟩,hBudget'⟩
  intro n hn hScale
  have hQ : 1 ≤ (p:ℝ)^b := one_le_pow₀ hp'.le
  exact hReady'.fields n hn (hScale.trans (Real.rpow_le_rpow_of_exponent_le hQ hC'))

end SemifieldMarkers.GraphUniform
