import CutOverlaps.HistoryMarkerChart
import DistinctPressure.PressureGenerators
import DistinctPressure.Products

/-! Match positive marker charts with the actual products counted
once by the pressure system, regardless of spelling multiplicity. -/

noncomputable section
open Set Filter Topology DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Markers
open Line
local notation "seg" => Line.segment

variable {A : Type*} {f : A → ℝ → ℝ}
open Pressure Pressure.Interval
open scoped Pointwise

variable (G : Generators A)

theorem interval (an : ∀ i, AnalyticOnNhd ℝ (G.map i) seg) : Interval G.map :=
  ⟨G.mapsTo,an,fun i x hx => ⟨G.lo_pos.trans_le (G.bounds i x hx).1,
    (G.bounds i x hx).2.trans_lt G.hi_lt⟩⟩

variable [Fintype A] [Nonempty A]

theorem first {α : Type*} [Monoid α] (S : System α) : S.maps 1 = S.letters :=
  pow_one _

theorem extend {α : Type*} [Monoid α] (S : System α) {n : ℕ}
    {u v : α} (hu : u ∈ S.maps n) (hv : v ∈ S.letters) : u * v ∈ S.maps (n+1) := by
  rw [S.maps_add,first]
  exact Finset.mem_mul.mpr ⟨u,hu,v,hv,rfl⟩

theorem support (c : A → MarkerChart seg) (hm : ∀ i, MapsTo (c i).C seg seg)
    (eq : ∀ i, (c i).C = G.map i) (h : MarkerChart seg)
    (n : ℕ) (w : Fin (n+1) → A) :
    ∃ b : Scale.Support G.family.system (n+1), ∀ x : unitInterval,
      (wordChart h c hm n w).C x = h.C (↑(b.val • x : unitInterval)) := by
  induction n with
  | zero =>
    have mem : G.letter (w 0) ∈ G.family.system.maps 1 := by
      rw [first]
      exact G.mem_letters.mpr ⟨_,rfl⟩
    refine ⟨⟨_,mem⟩,?_⟩
    intro x
    change h.C ((c (w 0)).C x) = h.C (G.map (w 0) x)
    rw [eq]
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih (fun k => w k.succ)
    have mem : b.val * G.letter (w 0) ∈ G.family.system.maps (n+1+1) := by
      exact extend _ b.property (G.mem_letters.mpr ⟨_,rfl⟩)
    refine ⟨⟨_,mem⟩,?_⟩
    intro x
    change (wordChart h c hm n (fun k => w k.succ)).C ((c (w 0)).C x) = _
    rw [eq]
    exact hb (G.restrict (w 0) x)

end CutOverlaps.History.Markers
