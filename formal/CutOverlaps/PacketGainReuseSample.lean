import CutOverlaps.PacketGainReuseOriginal

/-! Actual repeated sampling of m old records, an independent
pressure target and independent outer and middle data with their
joint law. The marker and clock may be read from the latter data. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

structure ThreeSegment (G : Generators σ) where
  E : Type
  [space : MeasurableSpace E]
  [atoms : MeasurableSingletonClass E]
  [finite : Fintype E]
  [live : Nonempty E]
  ν : Measure E
  [prob : IsProbabilityMeasure ν]
  outer : E → Piece G
  bridge : E → Piece G
  k : ℕ
  d : Scale.Support G.family.system k

attribute [instance] ThreeSegment.space ThreeSegment.atoms ThreeSegment.finite ThreeSegment.live
  ThreeSegment.prob

namespace ThreeSegment
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)

def render (e : s.E) (v : Word o.A m) (x : Scale.Support G.family.system n) : Piece G :=
  let suffix : Piece G := ⟨s.k,s.d⟩
  let old := (r.row v).join suffix
  let input := (s.bridge e).join old
  let target := Piece.join ⟨n,x⟩ (suffix.join input)
  (s.outer e).join target

theorem render_length (e : s.E) (v : Word o.A m) (x : Scale.Support G.family.system n) :
    (s.render r e v x).length =
      (s.outer e).length + (n + (s.k + ((s.bridge e).length + ((r.row v).length + s.k)))) :=
  rfl

include hn in
theorem actual (e : s.E) (v : Word o.A m) (x : Scale.Support G.family.system n) :
    0 < (s.render r e v x).length := by
  rw [render_length]
  omega

theorem row_prob (o : Source K) (m : ℕ) : IsProbabilityMeasure (Clock.row o m) :=
  Measure.isProbabilityMeasure_map (measurable_block 0 m).aemeasurable

def draw : Source K :=
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI : Nonempty (Scale.Support G.family.system n) := Scale.support_nonempty _ _
  letI := row_prob o m
  wordSource G analytic h ((s.ν.prod (Clock.row o m)).prod (targetLaw law))
    (fun a => (s.render r a.1.1 a.1.2 a.2).length)
    (fun a => (s.render r a.1.1 a.1.2 a.2).value)
    (fun a => s.actual r hn a.1.1 a.1.2 a.2)
    (m*o.slots) (Nat.mul_pos hm o.pos)

local notation "Q" => s.draw r analytic h law hn hm

def target : (Q).A → Scale.Support G.family.system n := Prod.snd

def copies : (Q).A → Word o.A m := fun a => a.1.2

def extras : (Q).A → s.E := fun a => a.1.1

def original : Original G Q where
  piece a := s.render r a.1.1 a.1.2 a.2
  positive a := s.actual r hn a.1.1 a.1.2 a.2
  action a z := original_eq G analytic (s.render r a.1.1 a.1.2 a.2).value z

theorem slots : (Q).slots = m*o.slots := rfl

theorem chosen (a : (Q).A) (z : unitInterval) : (Q).f a z =
    evaluate (s.outer a.1.1).value.val
      ((s.target r analytic h law hn hm a).val • (s.d.val •
       ((s.bridge a.1.1).value.val • oldAt o s.d.val a.1.2 z))) := by
  have inside : oldAt o s.d.val a.1.2 z = (r.row a.1.2).act (s.d.val • z) :=
    Subtype.ext (r.row_action a.1.2 (s.d.val • z))
  rw [inside]
  exact (s.original r analytic h law hn hm).action a z

def frame : Frame G o Q s.d (s.target r analytic h law hn hm)
    (s.copies r analytic h law hn hm) (s.extras r analytic h law hn hm) where
  outer e := (s.outer e).value.val
  bridge e := (s.bridge e).value.val
  weak_outer e := G.family.system.scale_le_one (s.outer e).value.property
  weak_bridge e := G.family.system.scale_le_one (s.bridge e).value.property
  action := s.chosen r analytic h law hn hm

end ThreeSegment
end DistinctPressure.PacketGain
