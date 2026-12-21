import CutOverlaps.FinitePast
import CutOverlaps.GridTree
import Mathlib.Topology.Order.MonotoneConvergence

/-! A single profile from nested finite readings. Both limits
are decreasing infima. Only finitely many past coordinates are
used in each application of the letter chain. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Components Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

structure Scales (A : Type*) [MeasurableSpace A] where
  atLevel : ℕ → Cells (Path A)
  nested : ∀ ⦃i j : ℕ⦄, i ≤ j → (atLevel j).refines (atLevel i)
  future : ∀ j x, later 0 ((atLevel j).atPoint x)

namespace Scales

variable (g : Scales A) (p : Process A)

def cost (j m : ℕ) :=
  entropy p.law univ (letter A) ((past A m).pair (g.atLevel j))

def price (j : ℕ) := ⨅ m, g.cost p j m

def terminal := ⨅ j, g.price p j

theorem cost_nonneg (j m : ℕ) : 0 ≤ g.cost p j m :=
  entropy_nonneg _ MeasurableSet.univ _ _

theorem price_le (j m : ℕ) : g.price p j ≤ g.cost p j m :=
  ciInf_le ⟨0,by rintro _ ⟨n,rfl⟩; exact g.cost_nonneg p j n⟩ m

theorem price_nonneg (j : ℕ) : 0 ≤ g.price p j :=
  le_ciInf (g.cost_nonneg p j)

theorem bdd : BddBelow (range (g.price p)) :=
  ⟨0,by rintro _ ⟨n,rfl⟩; exact g.price_nonneg p n⟩

theorem cost_anti (j : ℕ) : Antitone (g.cost p j) := by
  intro m n le
  exact entropy_mono _ MeasurableSet.univ _
    (((fst (past A n) (g.atLevel j)).trans (past_refines le)).pair (snd _ _))

theorem price_anti : Antitone (g.price p) := by
  intro i j h
  apply le_ciInf
  intro m
  exact (g.price_le p j m).trans (entropy_mono _ MeasurableSet.univ _ (under (g.nested h) _))

theorem limit : Tendsto (g.price p) atTop (𝓝 (g.terminal p)) :=
  tendsto_atTop_ciInf (g.price_anti p) (g.bdd p)

def profile (C : ℝ) (hc : 0 ≤ C) : Profile where
  C := C
  cost := hc
  e i := g.price p i - g.terminal p
  decreasing := fun _ _ h => sub_le_sub (g.price_anti p h) le_rfl
  nonneg := fun i => sub_nonneg.mpr (ciInf_le (g.bdd p) i)
  decay := by
    simpa only [sub_self] using (g.limit p).sub_const (g.terminal p)

theorem almost (j : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ m : ℕ, ∀ n ≥ m, g.cost p j n ≤ g.price p j + r := by
  obtain ⟨m,hm⟩ := exists_lt_of_ciInf_lt (show (⨅ k, g.cost p j k) < g.price p j + r from
    lt_add_of_pos_right _ hr)
  exact ⟨m,fun n h => (g.cost_anti p j h).trans hm.le⟩

end Scales
end CutOverlaps.Grid
