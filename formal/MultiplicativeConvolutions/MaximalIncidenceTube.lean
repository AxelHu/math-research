import MultiplicativeConvolutions.CompactIncidenceLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Selection of an actual plane of maximal qualifying dimension for the
original tube probability, and its one-dimension conditional gain. -/
noncomputable section
namespace MultiplicativeConvolutions.MaximalIncidenceTube
open Set MeasureTheory Module
open scoped Classical
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def tube (U : Submodule ℝ E) (t : ℝ) : Set (X×(E→L[ℝ]E)) :=
  {z | ‖z.2.comp U.starProjection‖≤t}

theorem measurable_tube (U : Submodule ℝ E) (t : ℝ) :
    MeasurableSet (tube (X:=X) U t) := by
  exact (((isClosed_le (continuous_id.clm_comp continuous_const).norm continuous_const :
    IsClosed {T : E→L[ℝ]E | ‖T.comp U.starProjection‖≤t}).measurableSet).preimage measurable_snd)

omit [MeasurableSpace X] in
theorem tube_zero {t : ℝ} (ht : 0≤t) : tube (X:=X) (⊥ : Submodule ℝ E) t=univ := by
  ext z
  simp [tube,Submodule.starProjection_bot,ht]

def qualifies (lam : Measure (X×(E→L[ℝ]E))) (a : ℕ→ℝ) (β : ℝ) (n : ℕ) (U : Submodule ℝ E) : Prop :=
  Real.exp (-β*(finrank ℝ U)*n)≤lam.real (tube U (Real.exp (-a (finrank ℝ U)*n)))

theorem maximal_tube (lam : Measure (X×(E→L[ℝ]E))) [IsProbabilityMeasure lam]
    (a : ℕ→ℝ) (β : ℝ) (n : ℕ) :
    ∃ U : Submodule ℝ E,qualifies lam a β n U ∧
       ∀ V : Submodule ℝ E,finrank ℝ U<finrank ℝ V→¬qualifies lam a β n V := by
  classical
  let p (d : ℕ) := ∃ U : Submodule ℝ E,finrank ℝ U=d ∧ qualifies lam a β n U
  have h0 : p 0 := ⟨⊥,finrank_bot ℝ E,by simp [qualifies,tube_zero (Real.exp_pos _).le]⟩
  obtain ⟨U,hU,hQ⟩ := Nat.findGreatest_spec (P:=p) (Nat.zero_le (finrank ℝ E)) h0
  refine ⟨U,hQ,fun V hV hVQ=>?_⟩
  have hmax := Nat.le_findGreatest (P:=p) V.finrank_le (show p (finrank ℝ V) from ⟨V,rfl,hVQ⟩)
  omega

theorem conditional_gain (lam : Measure (X×(E→L[ℝ]E))) [IsProbabilityMeasure lam]
    (a : ℕ→ℝ) (β : ℝ) (n : ℕ) (U V : Submodule ℝ E)
    (hU : qualifies lam a β n U) (hV : ¬qualifies lam a β n V)
    (hDim : finrank ℝ V=finrank ℝ U+1) (S : Set (X×(E→L[ℝ]E)))
    (hS : S⊆tube V (Real.exp (-a (finrank ℝ V)*n))) :
    lam.real S / lam.real (tube U (Real.exp (-a (finrank ℝ U)*n))) < Real.exp (-β*n) := by
  unfold qualifies at hU hV
  have hmass := (measureReal_mono hS (measure_ne_top _ _)).trans_lt (lt_of_not_ge hV)
  have hp := lt_of_lt_of_le (Real.exp_pos _) hU
  apply (div_lt_iff₀ hp).mpr
  refine hmass.trans_le ?_
  rw [hDim,Nat.cast_add,Nat.cast_one,show -β*((finrank ℝ U:ℝ)+1)*n=(-β*n)+(-β*(finrank ℝ U)*n) by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_left hU (Real.exp_pos _).le

end MultiplicativeConvolutions.MaximalIncidenceTube
