import CutOverlaps.HistoryNormalBlocks
import CutOverlaps.HistorySetsProjective
import CutOverlaps.PairCurveNormalize
import HolomorphicOverlaps.PlaneKoenigs

/-! Both scalar cases in a single chart. The axis case keeps a
complex neighborhood even when its real part is disconnected. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

open TestGeometry (product)
variable {D : ℝ} {I U V : Set ℂ} {q : ℂ}


def AxisDomain (Ω K : Set ℂ) (f : A → ℂ → ℂ) : Prop :=
  ∃ E : Set ℝ, IsOpen E ∧ K ⊆ Complex.ofReal '' E ∧ Complex.ofReal '' E ⊆ Ω ∧
    IsOpen (Ω \ Complex.ofReal '' E) ∧
    ∀ i, MapsTo (f i) (Complex.ofReal '' E) (Complex.ofReal '' E)

structure Centered (F : OpenFamily Ω f) (K : Set ℂ) (D : ℝ) : Prop where
  core : Core F K
  shape : Shape Ω f D
  gap : Gap F K D
  zero : 0 ∈ Ω
  bounded : Bornology.IsBounded Ω
  axis : D = 1 → AxisDomain Ω K f
  scale : ∃ w : List A, w ≠ [] ∧ ∃ q : ℂ, 0 < ‖q‖ ∧ ‖q‖ < 1 ∧
    (D = 1 → q.im = 0) ∧ (D = 2 → q.im ≠ 0) ∧ ∀ z ∈ Ω, RealMultipliers.word f w z = q * z

theorem Core.no_affine (c : Core F K) (geo : Shape Ω f D) (bad : Gap F K D) :
    ¬ AffineCoordinate Ω f := by
  obtain ⟨s,⟨hs,zero⟩,_⟩ := c.root
  exact fun aff => (c.gap_iff geo hs zero).mp bad (c.similarities geo aff hs zero)

theorem Core.center_axis (c : Core F K) (curve : InvariantCurve Ω (range f)) (bad : Gap F K 1) :
    ∃ U : Set ℂ, ∃ g : A → ℂ → ℂ, ∃ G : OpenFamily U g, ∃ L, Centered G L 1 := by
  have geo : Shape Ω f 1 := Or.inl ⟨rfl,curve⟩
  have nh : ¬ ConjugateHomothetic Ω (range f) := by
    rintro ⟨H,hol,inj,aff⟩
    refine c.no_affine geo bad ⟨H,hol,inj,?_⟩
    intro i
    obtain ⟨r,_,b,eq⟩ := aff (f i) (mem_range_self _)
    exact ⟨r,b,eq⟩
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨U,H,k,chart,m,_⟩ := Curve.normalized F (F.real_iff.mpr (Or.inl curve)) nh i
  have C : Change F m.family H k := ⟨chart,fun j _ hz => F.words chart [j] hz⟩
  refine ⟨U,_,m.family,_,C.image c,C.shape geo,(C.gap c).mpr bad,m.center,m.bounded,?_,
    [m.ref],by simp,m.ratio,?_,?_,fun _ => Complex.ofReal_im _,by norm_num,fun z hz => m.linear z hz⟩
  · intro _
    have sub : H '' K ⊆ m.locus := by
      rw [(C.image c).unique m.center]
      exact Cap.contained m.family m.center ⟨0,m.zero⟩ m.inside m.closed
        (by rintro _ ⟨i,rfl⟩; exact m.stable i)
    exact ⟨m.E,m.openE,sub,m.inside,m.closed,m.stable⟩
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using m.size.1
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using m.size.2


end CutOverlaps.History.Sets
