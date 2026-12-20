import LinearRate.TwoVariation
import ChainDynamics.Stability.Contract

/-! The full variation norm on the internal rank, in dual form. For each
fixed second input the pair test can be centered by a constant. In rank
two it then either copies the original test or reflects its value at the
second input. This preserves the entire interval of possible contrasts. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter Topology
open AnalyticSpectrum.Uncross.Dimension (pairTest)

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (D : Dimension X) (op : Operations X) (μ ν : ProbabilityMeasure X)

structure InteriorTest (f : X → ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ x, |f x| ≤ 1
  outside : ∀ x ∉ interiorSet D, f x = 0

/-- Full variation of the two restrictions, without the factor of one half. -/
def interiorVariation : ℝ :=
  sSup ((fun f : X → ℝ =>
    |(∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)|) '' {f | InteriorTest D f})

def InteriorBound (c b : ℝ) : Prop := ∀ f : X → ℝ, InteriorTest D f →
  |(∫ x, f x ∂(μ : Measure X)) - (∫ x, f x ∂(ν : Measure X)) - c| ≤ b

namespace InteriorTest

variable {D} {f : X → ℝ} (hf : InteriorTest D f)

include hf

theorem rank (h : D.dim ⊤ = 2) : D.RankTest f := by
  refine ⟨hf.measurable, ?_⟩
  intro x y hxy
  rcases hxy.eq_or_lt with he | hl
  · simp [he]
  have hr : 1 ≤ D.rankR y - D.rankR x := by
    apply le_sub_iff_add_le.mpr
    unfold Dimension.rankR
    rw [add_comm]
    exact_mod_cast Nat.succ_le_of_lt (D.strict hl)
  apply le_trans _ hr
  by_cases hx : x ∈ interiorSet D
  · have hy : y ∉ interiorSet D := by
      have hh := D.strict hl
      simp only [interiorSet, Set.mem_setOf_eq] at hx ⊢
      omega
    rw [hf.outside y hy, sub_zero]
    exact hf.bound x
  rw [hf.outside x hx, zero_sub, abs_neg]
  exact hf.bound y

include op in
theorem center (h : D.dim ⊤ = 2) (y : X) :
    InteriorTest D (fun x => pairTest f (x,y) - f y) := by
  have he (x : X) (hc : (x,y) ∉ crossings X) :
      pairTest f (x,y) - f y = f x := by
    have ho : x ≤ y ∨ y ≤ x := not_not.mp hc
    rcases ho with hl | hr
    · simp [pairTest, inf_eq_left.mpr hl, sup_eq_right.mpr hl]
    simp [pairTest, inf_eq_right.mpr hr, sup_eq_left.mpr hr]
  refine ⟨((hf.rank h).pair_right op y).measurable.sub measurable_const, ?_, ?_⟩
  · intro x
    by_cases hc : (x,y) ∈ crossings X
    · obtain ⟨_, _, hm, hj⟩ := data D h hc
      change |(f (x ⊓ y) + f (x ⊔ y)) - f y| ≤ 1
      rw [hf.outside _ hm, hf.outside _ hj, zero_add, zero_sub, abs_neg]
      exact hf.bound y
    rw [he x hc]
    exact hf.bound x
  intro x hx
  exact (he x (fun hc => hx (data D h hc).1)).trans (hf.outside x hx)

theorem test : Test f := fun ρ _ =>
  bounded_integrable hf.measurable (fun x => (abs_le.mp (hf.bound x)).1)
    (fun x => (abs_le.mp (hf.bound x)).2) ρ

theorem bound_tv :
    |(∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)| ≤ 2 * tv μ ν := by
  have hh := tv_integral μ ν hf.measurable (fun x => (abs_le.mp (hf.bound x)).1)
    (fun x => (abs_le.mp (hf.bound x)).2) (by norm_num)
  linarith only [hh]

end InteriorTest

theorem variation_le {b : ℝ} (hb : InteriorBound D μ ν 0 b) :
    interiorVariation D μ ν ≤ b := by
  unfold interiorVariation
  refine csSup_le ?_ ?_
  · exact ⟨_, fun _ => 0, ⟨measurable_const, by simp, by simp⟩, rfl⟩
  rintro _ ⟨f, hf, rfl⟩
  simpa only [sub_zero] using hb f hf

theorem variation_bound : InteriorBound D μ ν 0 (interiorVariation D μ ν) := by
  intro f hf
  rw [sub_zero]
  unfold interiorVariation
  refine le_csSup ?_ ⟨f, hf, rfl⟩
  refine ⟨2 * tv μ ν, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact InteriorTest.bound_tv μ ν hg

theorem variation_le_tv : interiorVariation D μ ν ≤ 2 * tv μ ν := by
  apply variation_le
  intro f hf
  rw [sub_zero]
  exact hf.bound_tv μ ν

theorem initial_loss_bound (hd : Measurable D.dim) :
    InteriorBound D μ ν (internal D μ - internal D ν) (2 * tv μ ν) := by
  intro f hf
  let U := interiorSet D
  have hU := interior_measurable D hd
  have hi : Measurable (bit U) := measurable_const.indicator hU
  have hg : Measurable (fun x => f x - bit U x) := hf.measurable.sub hi
  have ha (x : X) : -2 ≤ f x - bit U x := by
    linarith only [(abs_le.mp (hf.bound x)).1, bit_le U x]
  have hb (x : X) : f x - bit U x ≤ 0 := by
    by_cases hx : x ∈ U
    · rw [bit, Set.indicator_of_mem hx]
      exact sub_nonpos.mpr (abs_le.mp (hf.bound x)).2
    rw [hf.outside _ hx, bit, Set.indicator_of_notMem hx, sub_zero]
  have hh := tv_integral μ ν hg ha hb (by norm_num)
  have hu (ρ : ProbabilityMeasure X) : Integrable (bit U) (ρ : Measure X) :=
    (integrable_const _).indicator hU
  rw [integral_sub (hf.test _) (hu μ), integral_sub (hf.test _) (hu ν),
    bit_mass hU, bit_mass hU] at hh
  rw [show (0:ℝ)- -2 = 2 by norm_num, mul_comm] at hh
  unfold internal
  rw [show ∀ a b c d : ℝ, a - b - (c - d) = a - c - (b - d) by intros; ring]
  exact hh

end LinearRate.RankTwo
