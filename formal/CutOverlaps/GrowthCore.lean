import CutOverlaps.GrowthRestrict

/-! The exact rate in rational coordinates. All quantitative
bounds and the auxiliary compact exterior are constructed
from the maps. -/

noncomputable section
open Set Filter Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Growth
open Components Geometric Phase

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → ℂ → ℂ} {I J : Set ℂ}
    [CompactSpace I] {r : RegularSystem g I J} {s : Presentation r.inner K}
    {f : Angles.Readout ℂ K} {p : Process A}

variable {V : Set ℂ}

omit [MeasurableSingletonClass A] [Fintype A] [Fintype K] [CompactSpace I] in
theorem new_standard (v : RegularSystem g I V) (standard : Distortion.Standard f s) :
    Distortion.Standard (r := v) f s := by
  intro l L R B rank annulus pos slack
  have bands := standard (l := l) (v := rank) (R := R)
    ⟨annulus.levels,annulus.high,annulus.low⟩ pos slack
  exact ⟨bands.levels,bands.size,bands.norm,bands.chart⟩

omit [CompactSpace I] in
theorem new_experiment (v : RegularSystem g I V) (sampling : FiniteAngles p s f) :
    FiniteAngles (r := v) p s f := by
  intro ε pos
  obtain ⟨κ,hκ,T,k,good⟩ := sampling ε pos
  refine ⟨κ,hκ,T,k,?_⟩
  filter_upwards [good] with L data
  obtain ⟨e⟩ := data
  exact ⟨⟨e.l,e.width,e.pos,e.retained,e.mass,e.label,e.together,e.entropy⟩⟩

omit [Fintype K] in
theorem new_entropy (v : RegularSystem g I V) :
    Presentation.projectionEntropy (r := v) s p = s.projectionEntropy p := by
  unfold Presentation.projectionEntropy
  rfl

omit [Fintype K] in
theorem new_ratio (v : RegularSystem g I V) :
    Presentation.ratio (r := v) s p = s.ratio p := by
  unfold Presentation.ratio
  rw [new_entropy (r := r) v]
  unfold Presentation.lyapunov Presentation.speed
  rfl

theorem Germs.equality (letters : Germs g I) (hp : p.Positive)
    (conn : IsPreconnected I) (moves : Avoid.Moving r.inner)
    (standard : Distortion.Standard f s) (thin : s.ratio p < Fintype.card K)
    (sampling : FiniteAngles p s f) : rateOf r.inner p = s.projectionEntropy p := by
  have live : I.Nonempty := ⟨_,(s.point (Classical.arbitrary _)).property⟩
  have compact := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace I)
  obtain ⟨V,v,quot⟩ := letters.enclosure r compact conn
  letI : CompactSpace V := isCompact_iff_compactSpace.mp v.compact
  have growth := height_growth v live quot
  have low := (new_ratio (r := r) (s := s) (p := p) v).trans_lt thin
  have active : Avoid.Moving v.inner := moves
  have std : Distortion.Standard (r := v) f s := new_standard (r := r) (s := s) v standard
  have exp := new_experiment (r := r) (s := s) v sampling
  have eq := HeightGrowth.equality (r := v) (s := s) (f := f) (p := p)
    growth hp conn active std low exp
  exact eq.trans (new_entropy (r := r) (s := s) (p := p) v)

theorem Quotients.equality (letters : Quotients g I) (hp : p.Positive)
    (conn : IsPreconnected I) (moves : Avoid.Moving r.inner)
    (standard : Distortion.Standard f s) (thin : s.ratio p < Fintype.card K)
    (sampling : FiniteAngles p s f) : rateOf r.inner p = s.projectionEntropy p := by
  have live : I.Nonempty := ⟨_,(s.point (Classical.arbitrary _)).property⟩
  obtain ⟨c,R,_,pos,inside,_⟩ := disk r live
  have int : (interior I).Nonempty :=
    ⟨c,mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds c pos) inside)⟩
  exact (letters.germs int).equality hp conn moves standard thin sampling

end CutOverlaps.Growth
