import MultiplicativeConvolutions.EuclideanRankTest
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real

/-! The analytic power sublevel bound excludes zero determinants, and hence
gives full differential rank almost everywhere on the compact base. -/
noncomputable section
namespace MultiplicativeConvolutions.SublevelZeroRank
open Filter MeasureTheory Set Topology Module
open MultiplicativeConvolutions.EuclideanRankTest
open MultiplicativeConvolutions.CompactProjectionParameters

theorem null_of_power_sublevel {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (K : Set X) (f : X→ℝ) (α C : ℝ) (hα : 0<α)
    (h : ∀ u,0<u→u<1→ν.real {x∈K | |f x|≤u}≤C*u^α) : ν {x∈K | f x=0}=0 := by
  have he : Tendsto (fun n : ℕ=>C*Real.exp (-(n:ℝ))^α) atTop (𝓝 0) := by
    have h₀ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hα)).const_mul C
    simpa only [←Real.exp_mul,neg_mul,mul_zero] using h₀
  have hzero : ν.real {x∈K | f x=0}≤0 := by
    apply ge_of_tendsto he
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n from hn)
    have hu := Real.exp_pos (-(n:ℝ))
    have hsub : {x∈K | f x=0} ⊆ {x∈K | |f x|≤Real.exp (-(n:ℝ))} := fun x hx=>⟨hx.1,by rw [hx.2,abs_zero];exact hu.le⟩
    exact (measureReal_mono hsub (measure_ne_top ν _)).trans
      (h _ hu (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)))
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hzero ENNReal.toReal_nonneg) |>.resolve_right (measure_ne_top ν _)

theorem bad_rank_null {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (K : Set X) (A : X→EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J)
    (l : ℕ) (hJ : Fintype.card J=l+1)
    (α C : ℝ) (hα : 0<α) (h : ∀ u,0<u→u<1→ν.real {x∈K | |opTest l (A x)|≤u}≤C*u^α) :
    ν {x∈K | rankN (A x)≠Fintype.card J}=0 := by
  apply measure_mono_null _ (null_of_power_sublevel ν K _ α C hα h)
  intro x hx
  refine ⟨hx.1,(opTest_zero_iff l _).mpr ?_⟩
  have hr : rankN (A x)≤Fintype.card J := (LinearMap.range (A x).toLinearMap).finrank_le.trans_eq finrank_euclideanSpace
  have hne := hx.2
  omega

end MultiplicativeConvolutions.SublevelZeroRank
