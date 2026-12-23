import CutOverlaps.HistoryVarUpper
import CutOverlaps.PlaceSelectPulseFinal
import CutOverlaps.HistorySetsResult

/-! The inner variational problem is a minimum. The outer one is
expressed as a least upper bound, with ergodic laws only. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

open RealMultipliers DistinctPressure.Pressure.Covers
variable {K Ω : Set ℂ} {F : OpenFamily Ω q.map} {t : ℝ}

def values (a : A → ℝ) (b : A → ℂ) : Set ℝ :=
  {x | ∃ p : Law A, Ergodic (shift 1) p.μ ∧ IsLeast (range (p.score a b)) x}

theorem minimum (p : Law A) (b : A → ℂ) (pos : 0 < p.chi a) :
    ∃ x, IsLeast (range (p.score a b)) x := by
  obtain ⟨V,h⟩ := Law.least b pos
  refine ⟨_,⟨V,rfl⟩,?_⟩
  rintro _ ⟨U,rfl⟩
  exact h U

theorem ceiling (a : A → ℝ) (b : A → ℂ) : (2:ℝ) ∈ upperBounds (values a b) := by
  rintro x ⟨p,_,h⟩
  exact h.2 ⟨⊤,p.score_plane a b⟩

theorem floor (real : q.real) (h : t ∈ upperBounds (values q.factor q.b)) : 0 ≤ t := by
  let W := fun i : A => (fun _ : Fin 1 => i)
  let ν := Measure.dirac (Classical.arbitrary A)
  let p := Pulse.law W ν
  obtain ⟨x,hx⟩ := minimum p q.b (p.chi_pos real)
  refine le_trans ?_ (h (a := x) ⟨p,Pulse.ergodic W ν,hx⟩)
  obtain ⟨V,rfl⟩ := hx.1
  exact add_nonneg (Nat.cast_nonneg _) (div_nonneg (p.rate_nn _) (p.chi_pos real).le)

theorem box_le (c : Core F K) (real : q.real) (h : t ∈ upperBounds (values q.factor q.b)) :
    upperBox K ≤ ENNReal.ofReal t := by
  by_contra! bad
  obtain ⟨u,l,r⟩ := exists_between bad
  have fin : u ≠ ⊤ := ne_of_lt (r.trans_le le_top)
  obtain ⟨p,erg,le⟩ := Pulse.lower c real ((ENNReal.ofReal_toReal fin).trans_lt r)
  obtain ⟨x,min⟩ := minimum p q.b (p.chi_pos real)
  have high : x ≤ t := h ⟨p,erg,min⟩
  obtain ⟨V,rfl⟩ := min.1
  exact l.not_ge ((ENNReal.ofReal_toReal fin).symm.trans_le
    (ENNReal.ofReal_le_ofReal ((le V).trans high)))

theorem controls (c : Core F K) (real : q.real) :
    let d := (dimH K).toReal
    0 ≤ d ∧ dimH K = ENNReal.ofReal d ∧ upperBox K ≤ ENNReal.ofReal d ∧
      IsLUB (values q.factor q.b) d := by
  let d := (dimH K).toReal
  have le := (dimH_le_lower K).trans (lower_le_upper K)
  have bound := box_le c real (ceiling _ _)
  have fin : dimH K ≠ ⊤ := ne_of_lt ((le.trans bound).trans_lt ENNReal.ofReal_lt_top)
  have eq : ENNReal.ofReal d = dimH K := ENNReal.ofReal_toReal fin
  have region : Region q K := ⟨c.compact,c.live,c.forward⟩
  have up : d ∈ upperBounds (values q.factor q.b) := by
    rintro x ⟨p,erg,h⟩
    obtain ⟨V,v⟩ := region.ergodic_upper real p erg
    exact (h.2 ⟨V,rfl⟩).trans ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (v.trans_eq eq.symm))
  refine ⟨ENNReal.toReal_nonneg,eq.symm,box_le c real up,up,?_⟩
  intro x hx
  exact (ENNReal.ofReal_le_ofReal_iff (floor real hx)).mp (eq.trans_le (le.trans (box_le c real hx)))

end CutOverlaps.History.Sets.Variation
