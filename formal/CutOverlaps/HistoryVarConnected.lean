import CutOverlaps.HistoryVarLine
import Mathlib.Topology.LocallyConstant.Basic

/-! A connected family with continuous finite-window distributions
and positive mean cost. A strict obstruction is witnessed by a finite
window, so the uniquely obstructing line is locally constant. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

namespace Law

variable {T : Type*} [TopologicalSpace T] (p : T → Law A) {t : ℝ}

theorem persists (pos : ∀ x, 0 < (p x).chi a)
    (clock : Continuous fun x => (p x).chi a)
    (windows : ∀ V : Submodule ℝ ℂ, ∀ n, Continuous fun x => (p x).cost (onQuotient a b V) n)
    (x : T) (low : (p x).score a b V < t) :
    ∀ᶠ y in 𝓝 x, (p y).score a b V < t := by
  let f := onQuotient a b V
  have lim := (((p x).limit f).div_const ((p x).chi a)).const_add (finrank ℝ V : ℝ)
  obtain ⟨n,hn,cheap⟩ := ((eventually_gt_atTop 0).and (lim.eventually_lt_const low)).exists
  have ct := (((windows V n).div_const (n:ℝ)).div clock fun y => (pos y).ne').const_add
    (finrank ℝ V : ℝ)
  filter_upwards [ct.continuousAt.eventually_lt_const cheap] with y hy
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right
    ((p y).rate_le f hn) (pos y).le)).trans_lt hy

theorem constant [PreconnectedSpace T] (cap : t ≤ 2)
    (pos : ∀ x, 0 < (p x).chi a) (clock : Continuous fun x => (p x).chi a)
    (windows : ∀ V : Submodule ℝ ℂ, ∀ n, Continuous fun x => (p x).cost (onQuotient a b V) n)
    (bot : ∀ x, t ≤ (p x).score a b ⊥)
    (bad : ∀ x, ∃ V, (p x).score a b V < t)
    (x y : T) (low : (p x).score a b V < t) : (p y).score a b V < t := by
  choose L fail using bad
  have const : IsLocallyConstant L := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun z => ?_)
    filter_upwards [persists p pos clock windows z (fail z)] with w h
    exact unique (pos w) cap (bot w) (fail w) h
  have eq := (const.apply_eq_of_preconnectedSpace y x).trans
    (unique (pos x) cap (bot x) (fail x) low)
  rw [←eq]
  exact fail y

end Law

end CutOverlaps.History.Sets.Variation
