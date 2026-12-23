import CutOverlaps.HistoryGuardProjective
import CutOverlaps.PlaceSelectFieldFinal

/-! The projective conclusion uses only the initial coordinate,
not a supplied target domain, inverse, frame or arithmetic data. -/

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

def Fractional (Ω : Set ℂ) (f : A → ℂ → ℂ) : Prop :=
  ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H Ω ∧ InjOn H Ω ∧
    ∀ i, ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧
      ∀ z ∈ Ω, c * H z + d ≠ 0 ∧ H (f i z) = (a * H z + b)/(c * H z + d)

theorem Core.fractional_no_gap (c : Core F K) (geo : Shape Ω f D)
    (fraction : Fractional Ω f) : ¬ Gap F K D := by
  obtain ⟨H,hol,inj,step⟩ := fraction
  let k := Function.invFunOn H Ω
  have chart : Chart Ω (H '' Ω) H k := OpenFamily.chart F.op hol inj
  have eq : ∀ i, ∀ z ∈ Ω, conjugate H k f i (H z) = H (f i z) :=
    fun i _ hz => F.words chart [i] hz
  let G := Sim.transported F chart eq
  have C : Change F G H k := ⟨chart,eq⟩
  have sys : PlaceSelect.Projective.System (H '' Ω) (conjugate H k f) := by
    apply PlaceSelect.Projective.system_of_fraction
    intro i
    obtain ⟨a,b,c,d,det,rule⟩ := step i
    refine ⟨a,b,c,d,det,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [eq i z hz]
    exact rule z hz
  exact fun h => (C.image c).projective_no_gap Places.closure (C.shape geo) sys ((C.gap c).mpr h)

theorem projective_system (F : OpenFamily Ω f) (ho : o ∈ Ω) (geo : Shape Ω f D)
    (fraction : Fractional Ω f) :
    let K := attractor f o
    ∃! s : ℝ, 0 ≤ s ∧ pressure K F s = 0 ∧ Result K (min D s) :=
  (core F ho).no_gap geo ((core F ho).fractional_no_gap geo fraction)

theorem Core.similarities (c : Core F K) (geo : Shape Ω f D)
    (aff : AffineCoordinate Ω f) (hs : 0 ≤ s) (zero : pressure K F s = 0) :
    Result K (min D s) :=
  c.affine_coordinate Places.closure geo aff hs zero

end CutOverlaps.History.Sets
