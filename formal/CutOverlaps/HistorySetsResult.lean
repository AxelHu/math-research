import CutOverlaps.HistorySetsThreshold

/-! From scalar free selection to all four dimensions and the
ordinary logarithmic covering limit. -/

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

def Result (K : Set ℂ) (D : ℝ) : Prop :=
  let d := ENNReal.ofReal D
  (dimH K = d ∧ packing K = d ∧ lowerBox K = d ∧ upperBox K = d) ∧
    Tendsto (quotient K) (𝓝[>] 0) (𝓝 D)

theorem Core.of_lower (c : Core F K) (shape : Shape Ω f D)
    (hs : 0 ≤ s) (zero : pressure K F s = 0)
    (lower : ∀ t : ℝ, 0 < t → t < D → 0 < pressure K F t → ENNReal.ofReal t ≤ dimH K) :
    Result K (min D s) := by
  have up := c.upper_scalar shape hs zero
  have nn := le_min shape.positive.le hs
  have low : ENNReal.ofReal (min D s) ≤ dimH K := by
    by_contra! bad
    obtain ⟨x,hx,hx'⟩ := exists_between bad
    have finite : x ≠ ⊤ := ne_of_lt (hx'.trans ENNReal.ofReal_lt_top)
    have pos := ENNReal.toReal_pos (ne_of_gt ((bot_le.trans_lt hx) : 0 < x)) finite
    have back := ENNReal.ofReal_toReal finite
    have small : x.toReal < min D s := by
      have positive : 0 < min D s :=
        ENNReal.ofReal_pos.mp (bot_le.trans_lt (hx.trans hx'))
      exact (ENNReal.ofReal_lt_ofReal_iff positive).mp (back.trans_lt hx')
    obtain ⟨cap,lt⟩ := lt_min_iff.mp small
    exact hx.not_ge (back.symm.trans_le (lower _ pos cap (c.positive_below pos.le lt zero)))
  have l := low.trans (dimH_le_lower K)
  refine ⟨⟨le_antisymm ((dimH_le_lower K).trans ((lower_le_upper K).trans up)) low,
    le_antisymm ((packing_le_upper K).trans up) (low.trans (dimH_le_packing K)),
    le_antisymm ((lower_le_upper K).trans up) l,
    le_antisymm up (l.trans (lower_le_upper K))⟩,?_⟩
  exact quotient_limit c.live nn l up

theorem Core.selected (c : Core F K) (shape : Shape Ω f D)
    (hs : 0 ≤ s) (zero : pressure K F s = 0) (select : Selects F K D) :
    Result K (min D s) :=
  c.of_lower shape hs zero fun t pos cap high =>
    (select t pos cap high).lower c shape pos.le cap.le

end CutOverlaps.History.Sets
