import CutOverlaps.PacketGainBaseInner
import CutOverlaps.PacketGainRowDiameter

/-! The three-segment packet as a composition on the unit interval.
Everything between the two variable segments is fixed by the
external and middle labels. All factors may have repeated spellings. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type*}

theorem weak_action (g : LipEnd unitInterval) (bound : LipEnd.scale g ≤ 1)
    (x y : unitInterval) : dist (g • x) (g • y) ≤ dist x y :=
  (LipEnd.dist_le g x y).trans (mul_le_of_le_one_left dist_nonneg bound)

theorem product_stays (o : Source K) (v : Word o.A m) :
    MapsTo (product o.f v) Line.segment Line.segment := by
  suffices ∀ l (w : Path o.A), MapsTo (composeMaps o.f l w) Line.segment Line.segment from
    this m (MobiusOverlaps.Cuts.extend v)
  intro l w
  induction l with
  | zero => exact mapsTo_id _
  | succ l ih => exact ih.comp (o.sys.forward (w l))

def oldAt (o : Source K) (d : LipEnd unitInterval) (v : Word o.A m)
    (z : unitInterval) : unitInterval :=
  ⟨product o.f v (evaluate d z), product_stays o v (d • z : unitInterval).property⟩

structure Frame (G : Generators σ) (o q : Source K) (d : Scale.Support G.family.system k)
    (u : q.A → Scale.Support G.family.system n) (π : q.A → Word o.A m) (g : q.A → B) where
  outer : B → LipEnd unitInterval
  bridge : B → LipEnd unitInterval
  weak_outer : ∀ a, LipEnd.scale (outer a) ≤ 1
  weak_bridge : ∀ a, LipEnd.scale (bridge a) ≤ 1
  action : ∀ a, ∀ z : unitInterval,
    q.f a z = evaluate (outer (g a)) ((u a).val •
      (d.val • (bridge (g a) • oldAt o d.val (π a) z)))

variable {o q : Source K} {d : Scale.Support G.family.system k}
    {u : q.A → Scale.Support G.family.system n} {π : q.A → Word o.A m} {g : q.A → B}
    (frame : Frame G o q d u π g) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)

include frame analytic in
theorem Frame.close {x y : q.A} (same : g x = g y) (z : unitInterval) :
    letI := targetMetric G analytic d n
    dist (q.f x z) (q.f y z) ≤ dist (u x) (u y) +
      dist (oldAt o d.val (π x) z) (oldAt o d.val (π y) z) := by
  letI := targetMetric G analytic d n
  rw [frame.action,frame.action,same]
  let l := frame.bridge (g y)
  let v := oldAt o d.val (π x) z
  let w := oldAt o d.val (π y) z
  refine (weak_action _ (frame.weak_outer (g y)) _ _).trans ?_
  refine (dist_triangle _ ((u y).val • (d.val • (l • v))) _).trans (add_le_add ?_ ?_)
  · exact (uniform_distance G analytic d (u x) (u y) dist_nonneg).mp le_rfl (l • v)
  exact (weak_action _ (G.family.system.scale_le_one (u y).property) _ _).trans
    ((weak_action _ (G.family.system.scale_le_one d.property) _ _).trans
      (weak_action l (frame.weak_bridge (g y)) v w))

include frame analytic in
theorem Frame.sensitive :
    letI := targetMetric G analytic d n
    q.Sensitive (fun a => (g a,π a)) u := by
  letI := targetMetric G analytic d n
  intro x y eq z hz
  obtain ⟨same,old⟩ := Prod.mk.inj eq
  have bound := frame.close analytic same ⟨z,hz⟩
  rw [old,dist_self,add_zero] at bound
  exact bound

end DistinctPressure.PacketGain
