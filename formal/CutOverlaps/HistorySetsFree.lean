import CutOverlaps.HistorySetsPeriodic
import CutOverlaps.HistorySetsResult

/-! Free semigroups attain the original scalar pressure formula.
Only injectivity at equal lengths is needed. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure DistinctPressure.Pressure.Covers
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}
variable {E : Finset (Function.End Ω)} {D : ℝ}

theorem Core.free_selection (c : Core F K) (shape : Shape Ω f D) (free : Free Ω f) :
    Selects F K D := by
  intro s hs _ pos N B
  obtain ⟨M,grow⟩ := eventually_atTop.mp (c.retained_growth hs.le pos zero_lt_one 0 B)
  obtain ⟨n,hn,good⟩ := free.chosen F shape (max M N)
  exact ⟨n,(le_max_right _ _).trans hn,_,Finset.Subset.refl _,good,
    (grow n ((le_max_left _ _).trans hn) _ (by simp [Z])).le⟩

theorem Core.free_result (c : Core F K) (shape : Shape Ω f D) (free : Free Ω f)
    (hs : 0 ≤ s) (zero : pressure K F s = 0) : Result K (min D s) :=
  c.selected shape hs zero (c.free_selection shape free)

theorem free_system (F : OpenFamily Ω f) (ho : o ∈ Ω) (shape : Shape Ω f D)
    (free : Free Ω f) : let K := attractor f o
    ∃! s : ℝ, 0 ≤ s ∧ pressure K F s = 0 ∧ Result K (min D s) := by
  let c := core F ho
  obtain ⟨s,⟨hs,zero⟩,unique⟩ := c.root
  exact ⟨s,⟨hs,zero,c.free_result shape free hs zero⟩,fun a ha => unique a ⟨ha.1,ha.2.1⟩⟩

end CutOverlaps.History.Sets
