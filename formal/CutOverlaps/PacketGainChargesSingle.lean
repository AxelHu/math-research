import CutOverlaps.PacketGainChargesLaw
import CutOverlaps.PacketGainChargesFrame

/-! The one-segment construction uses independent public data and
one actual pressure target. The label including the full public data
and target is an exact one-packet report at every accuracy. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

theorem stitch_mem {α : Type*} [Monoid α] {S : System α} {x y : α}
    (hx : x ∈ S.maps n) (hy : y ∈ S.maps m) : x * y ∈ S.maps (n+m) := by
  classical
  rw [S.maps_add]
  exact Finset.mem_mul.mpr ⟨x,hx,y,hy,rfl⟩

def stitch {α : Type*} [Monoid α] {S : System α} (x : Scale.Support S n)
    (y : Scale.Support S m) : Scale.Support S (n+m) :=
  ⟨x.val * y.val,stitch_mem x.property y.property⟩

structure OneSegment (G : Generators σ) where
  E : Type
  [space : MeasurableSpace E]
  [atoms : MeasurableSingletonClass E]
  [finite : Fintype E]
  [live : Nonempty E]
  ν : Measure E
  [prob : IsProbabilityMeasure ν]
  length : E → ℕ
  outer : ∀ e, Scale.Support G.family.system (length e)
  k : ℕ
  d : Scale.Support G.family.system k

attribute [instance] OneSegment.space OneSegment.atoms OneSegment.finite OneSegment.live
  OneSegment.prob

namespace OneSegment

variable (s : OneSegment G) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) {w : LipEnd unitInterval → ℝ}
    (law : G.family.system.Target n w) (hn : 0 < n)

def draw (s : OneSegment G) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w) (hn : 0 < n) : Source K :=
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI : Nonempty (Scale.Support G.family.system n) := Scale.support_nonempty _ _
  wordSource G analytic h (s.ν.prod (targetLaw law))
    (fun z => s.length z.1 + n + s.k)
    (fun z => stitch (stitch (s.outer z.1) z.2) s.d)
    (fun z => hn.trans_le ((Nat.le_add_left n (s.length z.1)).trans (Nat.le_add_right _ s.k))) 1 Nat.one_pos

def target : (s.draw analytic h law hn).A → Scale.Support G.family.system n := Prod.snd

theorem law_target (x : Scale.Support G.family.system n) :
    (s.draw analytic h law hn).ν.real (s.target analytic h law hn ⁻¹' {x}) =
      Scale.law G.family.system n w x := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  exact target_draw s.ν (targetLaw law) (target_weight law) x

theorem action (a : (s.draw analytic h law hn).A) (z : unitInterval) :
    (s.draw analytic h law hn).f a z =
      evaluate (s.outer a.1).val ((s.target analytic h law hn a).val • (s.d.val • z)) :=
  original_eq G analytic (stitch (stitch (s.outer a.1) a.2) s.d) z

theorem exact_report (t : ℕ) {δ : ℝ} (nn : 0 ≤ δ) :
    Clock.LowCost (s.draw analytic h law hn) id t δ :=
  exact_forward _ (fun a b eq _ _ => by rw [show a = b from eq,dist_self]; exact (period_pos t).le) nn

end OneSegment
end DistinctPressure.PacketGain
