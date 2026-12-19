import MultiplicativeConvolutions.TubePlaneExtension
import MultiplicativeConvolutions.TubeExponentialScales

/-! Simultaneous decoder geometry on the incidence law. At a maximal tube,
given any exponential-size list of displacement candidates, the union of
all bad pairs has conditional probability at most exp(-n), without any
independence assumption on the pair events. -/
noncomputable section
namespace MultiplicativeConvolutions.TubeBadPairs
open Set Filter Module MeasureTheory
open scoped Classical InnerProductSpace BigOperators
open MultiplicativeConvolutions.MaximalIncidenceTube
open MultiplicativeConvolutions.TubePlaneExtension
open MultiplicativeConvolutions.TubeExponentialScales
universe v
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def bad (U : Submodule ℝ E) (y : E) (s t : ℝ) : Set (X×(E→L[ℝ]E)) :=
  {z | z∈tube U s ∧ 1≤‖Uᗮ.starProjection y‖ ∧ ‖z.2 y‖≤t}

theorem measurable_bad (U : Submodule ℝ E) (y : E) (s t : ℝ) :
    MeasurableSet (bad (X:=X) U y s t) := by
  have h : MeasurableSet {z : X×(E→L[ℝ]E) | ‖z.2 y‖≤t} :=
    ((isClosed_le (continuous_id.clm_apply continuous_const).norm continuous_const :
      IsClosed {T : E→L[ℝ]E | ‖T y‖≤t}).measurableSet).preimage measurable_snd
  by_cases hy : 1≤‖Uᗮ.starProjection y‖
  · simpa only [bad,hy,true_and] using (measurable_tube (X:=X) U s).inter h
  · simpa only [bad,hy,false_and,and_false,Set.setOf_false] using (MeasurableSet.empty : MeasurableSet (∅ : Set (X×(E→L[ℝ]E))))

theorem simultaneous_bad_pairs (lam : Measure (X×(E→L[ℝ]E))) [IsProbabilityMeasure lam]
    (A B β M C : ℝ) (hM : 0≤M) (hC : 0≤C) (hAB : A≤B) :
    ∀ᶠ n : ℕ in atTop,∃ U : Submodule ℝ E,
      let a (d : ℕ) := A-2*(d:ℝ)
      let s := Real.exp (-a (finrank ℝ U)*n)
      qualifies lam a β n U ∧
        ∀ {ι : Type v} [Fintype ι] (y : ι→E),
         (∀ i,‖y i‖≤M*Real.exp (n:ℝ)) →
         (Fintype.card ι:ℝ)≤Real.exp ((β-1)*n) →
         lam.real (⋃ i,bad U (y i) s (C*Real.exp (-B*n))) / lam.real (tube U s)≤Real.exp (-(n:ℝ)) := by
  filter_upwards [eventually_enlarge M C hM hC] with n hn
  let a (d : ℕ) := A-2*(d:ℝ)
  obtain ⟨U,hU,hmax⟩ := maximal_tube lam a β n
  let s := Real.exp (-a (finrank ℝ U)*n)
  refine ⟨U,hU,?_⟩
  intro ι _ y hR hCard
  let S (i : ι) := bad (X:=X) U (y i) s (C*Real.exp (-B*n))
  have hp : 0<lam.real (tube U s) := (Real.exp_pos _).trans_le hU
  have each (i : ι) : lam.real (S i)≤Real.exp (-β*n)*lam.real (tube U s) := by
    by_cases hsep : 1≤‖Uᗮ.starProjection (y i)‖
    · let V := U⊔Submodule.span ℝ {y i}
      have hd : finrank ℝ V=finrank ℝ U+1 := extension_dimension U (y i) hsep
      have hsub : S i⊆tube V (Real.exp (-a (finrank ℝ V)*n)) := by
        intro z hz
        have h₀ := extension_bound z.2 U (y i) (Real.exp_pos _).le
          (mul_nonneg hC (Real.exp_pos _).le) (mul_nonneg hM (Real.exp_pos _).le) hz.1 hsep hz.2.2 (hR i)
        have hs := hn (a (finrank ℝ U)) B (by dsimp [a];linarith [Nat.cast_nonneg (α:=ℝ) (finrank ℝ U)])
        have hrewrite : a (finrank ℝ V)=a (finrank ℝ U)-2 := by rw [hd];dsimp [a];push_cast;ring
        exact h₀.trans (hrewrite ▸ hs)
      exact ((div_lt_iff₀ hp).mp (conditional_gain lam a β n U V hU (hmax V (by omega)) hd (S i) hsub)).le
    · have h0 : S i=∅ := eq_empty_iff_forall_notMem.mpr (fun _ hz=>hsep hz.2.1)
      rw [h0,measureReal_empty]
      exact mul_nonneg (Real.exp_pos _).le hp.le
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ i,lam.real (S i) := measureReal_iUnion_fintype_le S
    _ ≤ ∑ _i : ι,Real.exp (-β*n)*lam.real (tube U s) := Finset.sum_le_sum (fun i _=>each i)
    _ = ((Fintype.card ι:ℝ)*Real.exp (-β*n))*lam.real (tube U s) := by simp [mul_assoc]
    _ ≤ (Real.exp ((β-1)*n)*Real.exp (-β*n))*lam.real (tube U s) := by gcongr
    _ = _ := by rw [←Real.exp_add];congr 2;ring

end MultiplicativeConvolutions.TubeBadPairs
