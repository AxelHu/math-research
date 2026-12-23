import CutOverlaps.PacketGainChargesNorm

/-! A single distortion charge for the entire old segment and
one for the new target, even if both lengths grow. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

variable {o q : Source K} {d : Scale.Support G.family.system k}
    {u : q.A → Scale.Support G.family.system n} {π : q.A → Word o.A m} {g : q.A → B}

def symbolCost (G : Generators σ) := -Pressure.bits G.lo

theorem Frame.charge (f : Frame G o q d u π g)
    (D : Distortion.Data G.map Line.segment) (D₀ : Distortion.Data o.f Line.segment)
    {A W : ℝ}
    (left : ∀ b, Charge (fun x => f.outer b • x) A)
    (middle : ∀ b, Charge (fun x => f.bridge b • x) W)
    (i : q.A) (x : unitInterval) (y : unitInterval) :
    Source.loss (q.f i) x ≤ Pressure.loss G.family.system.scale (u i).val +
      Source.loss (product o.f (π i)) y +
        (A + W + 2*k*symbolCost G + Pressure.bits D.maximum + Pressure.bits D₀.maximum) := by
  have suffix := raw_charge d.property
  have old := old_charge o D₀ (π i) y
  have first := word_scale D (u i).property
  have joint := (left (g i)).comp
    (first.comp (suffix.comp ((middle (g i)).comp (old.comp suffix))))
  have e : Extends
      (fun z : unitInterval => f.outer (g i) • ((u i).val • (d.val •
        (f.bridge (g i) • oldAt o d.val (π i) z)))) (q.f i) :=
    ⟨fun z => (f.action i z).symm,fun z hz => (q.sys.analytic i z hz).differentiableAt⟩
  refine (joint.loss e x).trans_eq ?_
  unfold symbolCost
  ring

theorem single_charge (D : Distortion.Data G.map Line.segment)
    (r : q.A → LipEnd unitInterval) {A : ℝ}
    (left : ∀ i, Charge (fun x => r i • x) A)
    (action : ∀ i, ∀ z : unitInterval, q.f i z = evaluate (r i) ((u i).val • (d.val • z)))
    (i : q.A) (x : unitInterval) :
    Source.loss (q.f i) x ≤ Pressure.loss G.family.system.scale (u i).val +
      (A + k*symbolCost G + Pressure.bits D.maximum) := by
  have joint := (left i).comp ((word_scale D (u i).property).comp (raw_charge d.property))
  have e : Extends (fun z : unitInterval => r i • ((u i).val • (d.val • z))) (q.f i) :=
    ⟨fun z => (action i z).symm,fun z hz => (q.sys.analytic i z hz).differentiableAt⟩
  refine (joint.loss e x).trans_eq ?_
  unfold symbolCost
  ring

theorem inverse_word {r : ℕ}
    (short : ∀ i, ∃ l : ℕ, ∃ w : Scale.Support G.family.system l,
      (∀ z : unitInterval, q.f i z = evaluate w.val z) ∧ l * symbolCost G ≤ r) :
    q.Inverse r := by
  intro i x hx y hy
  obtain ⟨l,w,action,length⟩ := short i
  have bound := ((raw_charge w.property).weaken length) ⟨x,hx⟩ ⟨y,hy⟩
  rw [Real.rpow_natCast] at bound
  have hx' : q.f i x = evaluate w.val ⟨x,hx⟩ := action ⟨x,hx⟩
  have hy' : q.f i y = evaluate w.val ⟨y,hy⟩ := action ⟨y,hy⟩
  rw [hx',hy']
  exact bound

end DistinctPressure.PacketGain
