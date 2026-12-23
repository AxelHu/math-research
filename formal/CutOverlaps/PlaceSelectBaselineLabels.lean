import CutOverlaps.PlaceSelectBaselineRecover

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield

open DistinctPressure

theorem cluster_nested {M j t u : ℕ} {Y B : Type*} [MetricSpace B]
    (f : Y → B) (le : t ≤ u) {x y : Y} (eq : cluster f M j u x = cluster f M j u y) :
    cluster f M j t x = cluster f M j t y := by
  let r := Set.rangeFactorization f
  have h : Scale.label (period u / (M:ℝ)^j) (r x) =
      Scale.label (period u / (M:ℝ)^j) (r y) := Subtype.ext eq
  have a := Scale.parent_label (X := Set.range f) (div_le_div_of_nonneg_right
    (tolerance_anti (Nat.cast_le.mpr le)) (by positivity : 0 ≤ (M:ℝ)^j))
  exact congrArg Subtype.val ((a (r x)).trans ((congrArg _ h).trans (a (r y)).symm))

end Shield

namespace Pack
open Cells DistinctPressure.PacketGain

variable (q : Pack A) variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)


open Shield

variable {t u E : ℕ} (w : List A)

local notation "run" => RealMultipliers.word φ

def ended (x : Word q.R m) : C(I,ℂ) :=
  ⟨fun z => run (q.row x ++ w) z,((F.hol _).continuousOn.mono p.base).restrict⟩

def oldTag (t : ℕ) (x : Word q.R m) : C(I,ℂ) :=
  letI : CompactSpace I := isCompact_iff_compactSpace.mp p.compact
  cluster (q.ended p w) (Fintype.card q.R) m t x

variable {x y : Word q.R m}

theorem old_nested (le : t ≤ u) (eq : q.oldTag p w u x = q.oldTag p w u y) :
    q.oldTag p w t x = q.oldTag p w t y := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp p.compact
  exact cluster_nested (q.ended p w) (M := Fintype.card q.R) (j := m)
    (x := x) (y := y) le eq

theorem old_near (eq : q.oldTag p w t x = q.oldTag p w t y) {z : ℂ} (hz : z ∈ I) :
    dist (run (q.row x ++ w) z) (run (q.row y ++ w) z) ≤ period t := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp p.compact
  have h := cluster_diameter (q.ended p w) (M := Fintype.card q.R) Fintype.card_pos
    (j := m) (by simp [Word]) (t := t) (x := x) (y := y) eq
  exact (ContinuousMap.dist_le (period_pos t).le).mp h ⟨z,hz⟩

theorem old_edge (budget : t + Fintype.card q.R*m ≤ E)
    (low : ∀ z ∈ I, dist (run (q.row x ++ w) z) (run (q.row y ++ w) z) ≤ period E) :
    q.oldTag p w t x = q.oldTag p w t y := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp p.compact
  by_contra ne
  have h := cluster_gap (q.ended p w) (M := Fintype.card q.R) Fintype.card_pos
    (j := m) (t := t) (x := x) (y := y) ne
  rw [← Phase.finer] at h
  exact h.not_ge ((ContinuousMap.dist_le (period_pos _).le).mpr
    (fun z => (low _ z.property).trans (TestGeometry.mesh_mono budget)))

end Pack

namespace Shield

variable {M t E : ℕ} {X : Type*} [Fintype X] (a : Target φ I M n X)

local notation "run" => RealMultipliers.word φ

theorem Target.front_edge (live : 1 ≤ M) (budget : t + M*n ≤ E)
    {x y : X} (low : ∀ z ∈ I, dist (run (a.word x) z) (run (a.word y) z) ≤ period E) :
    a.tag t x = a.tag t y := by
  by_contra ne
  obtain ⟨z,hz,far⟩ := a.apart live ne
  rw [← Phase.finer] at far
  exact far.not_ge ((low z hz).trans (TestGeometry.mesh_mono budget))

end Shield

end CutOverlaps.History.Sets
