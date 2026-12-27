import OneStatePair.PairLaw
import OneStatePair.PairRecovery
import OneStatePair.Example
import OneStatePair.LengthCriterion
import OneStatePair.WindowRatio

/-!
# Dimension and exact overlaps from one pair of common states

This file spells out the conditional entropies in the variational formula.
A uniform lower estimate allows the family being tested to vary with the length.

See also `Rows.original` for the rank gap and sparse witnesses, and
`Windows.original` for recovery by triangular averages.
`Windows.short_value` treats quotients of dimension at most one.
`Windows.Alternating.reversal` gives a counterexample at an arbitrary finite scale.
`Windows.Alternating.classification` identifies all rational overlap parameters in this example.
`Windows.Lengths.original` treats weighted samples. `Windows.Lengths.criterion`
gives the sharp universal condition. `Windows.Lengths.wide` allows an empty
central block, and `Windows.Lengths.calibrated` checks the corrected example.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s t : ℕ} {D : ℝ}

/-- A score in dimension units, computed from a single conditional law. -/
def rowScore (s t : ℕ) (T V : Candidate p S) (m : ℕ) :=
  (height s V : ℝ) - height s T +
    Report.H (ProbabilityTheory.cond p.μ (edge p s t m)) ((S.scheme V).representative m) /
      m * (Real.log 2 / Trip.chi p S.ρ)

def minimum (s t : ℕ) (T : Candidate p S) (m : ℕ) :=
  sInf ((fun V => rowScore s t T V m) '' (Ici T))

omit [Nonempty A] in
theorem price_eq (T V : Candidate p S) {m : ℕ} (hm : 0 < m) (pos : 0 < mass p s t m) :
    (single p s t).price s t T V m = rowScore s t T V m := by
  rw [one_price _ _ _ _ hm,read_eq _ pos]
  rfl

/-- The infimum over all extensions is attained on a finite list.
For m>0 the offset set of the width-one menu consists of m alone. -/
theorem search (hs : s ∈ p.active) (T : Candidate p S) {m : ℕ} (hm : 0 < m)
    (pos : 0 < mass p s t m) :
    minimum s t T m = (single p s t).first s t T m ∧
    ∃ X ∈ menu s t T (m-1) 1, rowScore s t T X m = minimum s t T m ∧
      ∀ W, T ≤ W → rowScore s t T X m ≤ rowScore s t T W m := by
  obtain ⟨X,x,eq,best⟩ := (single p s t).scan hs t T m
  have low (W) (w : T ≤ W) : rowScore s t T X m ≤ rowScore s t T W m := by
    rw [←price_eq T X hm pos,←price_eq T W hm pos]
    exact best W w
  have a : IsLeast ((fun W => rowScore s t T W m) '' (Ici T)) (rowScore s t T X m) := by
    refine ⟨⟨X,menu_selected x,rfl⟩,?_⟩
    rintro _ ⟨W,w,rfl⟩
    exact low W w
  rw [price_eq T X hm pos] at eq
  exact ⟨a.csInf_eq.trans eq,X,x,a.csInf_eq.symm,low⟩

theorem row_gap (hs : s ∈ p.active) (ht : t ∈ p.active) (T : Candidate p S)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ m in reachable p s t, ∀ V, value s T V < rowScore s t T V m + ε := by
  have steps : ∀ᶠ m in reachable p s t, 0 < m :=
    (large p s t).eventually (eventually_gt_atTop (0:ℕ))
  filter_upwards [(consistent hs ht T).lower pos,steps,live p s t] with m h hm q
  intro W
  rw [←price_eq T W hm q]
  exact h W

theorem limit_minimum (hs : s ∈ p.active) (ht : t ∈ p.active)
    (least : IsLeast (S.scores T s) D) :
    Tendsto (minimum s t T) (reachable p s t) (𝓝 D) := by
  apply (Schedule.first_limit (consistent hs ht T) hs least).congr'
  have steps : ∀ᶠ m in reachable p s t, 0 < m :=
    (large p s t).eventually (eventually_gt_atTop (0:ℕ))
  filter_upwards [steps,live p s t] with m hm q
  exact (search hs T hm q).1.symm

end CutOverlaps.History.Junction.Witness.Windows.Rows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E]

/-- The main formula with the actual coding measure on the left and a
single conditional word law at every positive length on the right. -/
theorem dimension (b : A → E) (U : A → E ≃ₗᵢ[ℝ] E) (r : A → ℝ)
    (pos : ∀ a, 0 < r a) (small : ∀ a, r a < 1)
    (μ : Measure (Path A)) [prob : IsProbabilityMeasure μ]
    (erg : Ergodic (shift 1) μ) (ac : μ ≪ joint μ 0) :
    let S := (SimInput.mk b U r pos small).system
    let P := Law.mk μ erg ac
    ∃ D : ℝ, Ball.Hausdorff (S.measure P) D ∧
      ∃ d : ℕ, 0 < d ∧ ∀ s ∈ P.active, ∀ t ∈ P.active, ∃ a, ResidueLaw P s t d a ∧
        Tendsto (minimum s t (S.bottom P)) (reachable P s t) (𝓝 D) ∧
        Tendsto (fun k : ℕ => minimum s t (S.bottom P) (k*d+a)) atTop (𝓝 D) := by
  let g := SimInput.mk b U r pos small
  let P := Law.mk μ erg ac
  let T := g.system.bottom P
  obtain ⟨dim,d,hd,h⟩ := original b U r pos small μ erg ac
  refine ⟨g.system.relative T,dim,d,hd,?_⟩
  intro i hi j hj
  obtain ⟨a,law,recov,_⟩ := h i hi j hj
  have lim := limit_minimum hi hj recov.1
  exact ⟨a,law,lim,lim.comp (along_class hd law)⟩

end CutOverlaps.History.Junction.Witness.Windows.Rows
end
