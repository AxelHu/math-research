import CutOverlaps.HistoryGuardAvailable
import CutOverlaps.PlaceSelectBalanceFinal
import CutOverlaps.PlaceSelectActionFinal

/-! Projective scalar formulas by free selection. The affine case
uses the same narrowing theorem as the irreducible matrix case.
There is no variational principle or stationary-source hypothesis. -/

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

namespace Guard
variable {q : Sim.Frame A}

omit [Fintype A] [Nonempty A] in
theorem tag_for (geo : Shape Ω q.map D) : ∃ z : List A, D = 2 → (lin q z).im ≠ 0 := by
  rcases geo with ⟨rfl,_⟩ | ⟨rfl,nr⟩
  · exact ⟨[],fun e => by norm_num at e⟩
  unfold AllReal at nr
  push Not at nr
  obtain ⟨z,_,p,_,_,e⟩ := nr
  rw [der] at e
  exact ⟨z,fun _ => e⟩

theorem selects {F : OpenFamily Ω q.map} (cut : Arithmetic) (c : Core F K)
    (geo : Shape Ω q.map D) : Selects F K D := by
  obtain ⟨z,tag⟩ := tag_for geo
  intro s hs _ g
  obtain ⟨r⟩ := series c hs g
  exact r.available c cut hs z tag

end Guard

namespace Core
variable (c : Core F K)
include c

theorem affine_coordinate (cut : Guard.Arithmetic) (geo : Shape Ω f D)
    (aff : AffineCoordinate Ω f) (hs : 0 ≤ s) (zero : pressure K F s = 0) :
    Result K (min D s) := by
  obtain ⟨m⟩ := Sim.normalize F aff
  have C : Change F m.family m.h m.k := ⟨m.chart,m.eq⟩
  exact C.selected c geo hs zero (Guard.selects cut (C.image c) (C.shape geo))

theorem projective (cut : Guard.Arithmetic) (geo : Shape Ω f D)
    (sys : PlaceSelect.Projective.System Ω f) (hs : 0 ≤ s) (zero : pressure K F s = 0) :
    Result K (min D s) := by
  have cases : D = 1 ∨ D = 2 ∧ ¬ AllReal Ω f := geo.imp_left And.left
  rcases sys.alternative cut c cases with aff|free
  · exact c.affine_coordinate cut geo aff hs zero
  exact c.selected geo hs zero free

theorem projective_no_gap (cut : Guard.Arithmetic) (geo : Shape Ω f D)
    (sys : PlaceSelect.Projective.System Ω f) : ¬ Gap F K D := by
  obtain ⟨s,⟨hs,zero⟩,_⟩ := c.root
  exact fun bad => (c.gap_iff geo hs zero).mp bad (c.projective cut geo sys hs zero)

end Core

theorem in_projective_chart (F : OpenFamily Ω f) (ho : o ∈ Ω) (cut : Guard.Arithmetic)
    (geo : Shape Ω f D) {U : Set ℂ} {g : A → ℂ → ℂ} {h k : ℂ → ℂ}
    {G : OpenFamily U g} (C : Change F G h k) (sys : PlaceSelect.Projective.System U g) :
    let K := attractor f o
    ∃! s : ℝ, 0 ≤ s ∧ pressure K F s = 0 ∧ Result K (min D s) := by
  let c := core F ho
  exact c.no_gap geo (fun bad =>
    (C.image c).projective_no_gap cut (C.shape geo) sys ((C.gap c).mpr bad))

end CutOverlaps.History.Sets
