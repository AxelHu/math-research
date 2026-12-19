import SemifieldMarkers.GraphAssembly
import SemifieldMarkers.ThresholdExtras

namespace SemifieldMarkers.GraphUniform

open Filter MvPolynomial Module
open SemifieldMarkers.FiniteGeometry SemifieldMarkers.GeometricPencils
open SemifieldMarkers.GraphAssembly SemifieldMarkers.TraceCharacter
open scoped Classical

structure Ready (p d b : ℕ) (c : ℝ) : Prop where
  positive : scalarThreshold p d b c
  fields : ∀ N : ℕ, 1 ≤ N → (N:ℝ) ≤ ((p:ℝ)^b)^c →
    (d:ℝ) < (p:ℝ)^b ∧ ((N+1:ℕ):ℝ) < (p:ℝ)^b ∧ ((d*(2*N):ℕ):ℝ) < (p:ℝ)^b

theorem scalarThreshold_mono {p d b : ℕ} {c C : ℝ} (hp : 1 ≤ p) (hc : c ≤ C)
    (h : scalarThreshold p d b C) : scalarThreshold p d b c := by
  intro t s L n r B hr hB hts hL hn α hα
  have hq : 1 ≤ (p:ℝ)^b := one_le_pow₀ (by exact_mod_cast hp)
  have hC : ((p:ℝ)^b)^c ≤ ((p:ℝ)^b)^C := Real.rpow_le_rpow_of_exponent_le hq hc
  have hNeg : ((p:ℝ)^b)^(-C) ≤ ((p:ℝ)^b)^(-c) :=
    Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg hc)
  exact h t s L n r B hr hB
    (hts.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
    (hL.trans hC) (hn.trans hC) α (hNeg.trans hα)

theorem eventually_ready (p d : ℕ) (hp : 1 < p) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop, Ready p d b c := by
  obtain ⟨C,hC,hE⟩ := eventually_scalarThreshold p d hp hd
  let c := min C (1/4:ℝ)
  have hc : 0 < c := lt_min hC (by norm_num)
  have hc1 : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hPower : Tendsto (fun b : ℕ => (p:ℝ)^b) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hp'
  have hFields := hPower.eventually (SemifieldMarkers.ThresholdExtras.eventually_movement_card d hd c hc1)
  refine ⟨c,hc,?_⟩
  filter_upwards [hE,hFields] with b h₁ h₂
  exact ⟨scalarThreshold_mono hp.le (min_le_left _ _) h₁,h₂.2⟩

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
theorem main_positive {d : ℕ} {c : ℝ}
    (hReady : Ready p d b c)
    (hd : 1 ≤ d) (hdp : d < p) (hb : 1 ≤ b)
    (hr : 0 < r) (hn : n+1 < 2*r) (hrm : r ≤ m+1) (hml : m+1 ≤ l) (hln : l < n+1)
    (hSize : ((n+1 : ℕ):ℝ) ≤ ((p:ℝ)^b)^c)
    (hLabels : (q:ℝ) ≤ ((p:ℝ)^b)^c)
    (hTests : (t:ℝ)+s ≤ c*b)
    (hLow : ((p:ℝ)^b)^(-c) ≤ (Nat.card cfg.keepLow : ℝ)/(Nat.card U : ℝ))
    (hHas : ∃ v, filterOf cfg v ∈ cfg.keepHigh)
    (hPsi : ∀ i, (cfg.Psi i).totalDegree≤d)
    (P : Fin t → MvPolynomial (Fin (n+1)) k) (hP : ∀ i, (P i).totalDegree≤d)
    (hFilter : ∀ v, filterOf cfg v = fun i => Algebra.trace (ZMod p) k (eval (eV v) (P i)))
    (hCase : l=m+1 ∨ ∀ i, (P i).totalDegree≤1) :
    0 < Nat.card (Common g cfg) := by
  classical
  let x₀ : Fin r → k := fun _ => 1
  have hx₀ : x₀≠0 := by
    intro h
    exact one_ne_zero (congrFun h ⟨0,hr⟩)
  let h₀ := dirOf g eH x₀ hx₀
  letI : Nonempty (FiniteGeometry.Directions g.H) :=
    ⟨Projectivization.mk k h₀.val h₀.property⟩
  letI : Nontrivial g.H := ⟨⟨h₀.val,0,h₀.property⟩⟩
  have hH : 1 < Nat.card g.H := by
    rw [← Fintype.card_eq_nat_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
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
  apply positive_at_threshold g cfg eH hr hb hH hReady.positive hTests hLabels hSize hLow hHas
  rcases hCase with he|hAff
  · have hCover : finrank k W < finrank k g.H + finrank k (LinearMap.range g.L) := by
      rw [hW,hRankH,hL]
      omega
    cases he
    exact finite_square_original_filter g cfg eH eU eV eW d hPsi hb (le_refl b)
      eZ hr hn (by omega) hCover x₀ hx₀ hqD hqMul hchar tr ht P hP hFilter
  · have hProper : LinearMap.range g.L < ⊤ :=
      Submodule.lt_top_of_finrank_lt_finrank (by rw [hL,hW]; exact hln)
    have hRange : finrank k V < finrank k g.H + finrank k U := by
      rw [hV,hRankH,hU]
      omega
    exact finite_linear_original_filter g cfg eH eU eV eW d hPsi hb (le_refl b)
      hd hr hn hProper hRange x₀ hx₀ hqD hqN hchar tr ht P hAff hFilter

end Graph
end SemifieldMarkers.GraphUniform
