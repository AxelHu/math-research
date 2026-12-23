import CutOverlaps.HistorySetsFormula

/-! Apply the scalar stationary formula to the actual retained
alphabet. The Gibbs weights use the original compact set, even
when the attractor of the subsystem is strictly smaller. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}
variable {E : Finset (Function.End Ω)} {D : ℝ}

omit [Nonempty A]

theorem Chosen.lower (c : Core F K) (shape : Shape Ω f D) (q : Control F K)
    (good : Chosen E D) (sub : E ⊆ level F n) (hn : 0 < n) (long : q.N ≤ n)
    (hs : 0 ≤ s) (cap : s ≤ D) (large : q.C^s ≤ part E (scale K) s) :
    ENNReal.ofReal s ≤ dimH K := by
  obtain ⟨o,ho⟩ := F.conn.nonempty
  letI := Finset.nonempty_coe_sort.mpr good.live
  have inside := good.subset sub hn c ho
  have pos (a) (ha : a ∈ E) : 0 < scale K a := c.pos (sub ha)
  let w := gibbs E (scale K) s
  have prob : ∑ x : ↥E, w x.val = 1 := by
    rw [Finset.sum_coe_sort E w]
    exact gibbs_sum good.live pos s
  refine le_trans ?_ (dimH_mono inside)
  refine (good.free_family).distribution (good.open_family sub hn)
    (good.shape sub shape) ho cap (fun x => w x.val)
    (fun x => gibbs_pos pos x.property s) prob ?_
  intro a x hx
  have ha := sub a.property
  have hy := inside hx
  change gibbs E (scale K) s a.val ≤ slope a.val x ^ s
  rw [gibbs_mem a.property,div_le_iff₀ (part_pos good.live pos s)]
  have comp := Real.rpow_le_rpow (c.pos ha).le (q.ratio n long _ ha x hy) hs
  rw [Real.mul_rpow q.pos.le (c.positive ha hy).le,mul_comm] at comp
  exact comp.trans (mul_le_mul_of_nonneg_left large (Real.rpow_nonneg (c.positive ha hy).le s))

end CutOverlaps.History.Sets
