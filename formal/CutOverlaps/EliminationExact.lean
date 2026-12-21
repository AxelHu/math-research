import CutOverlaps.EliminationGerm

/-! Exact product entropy on a complex core from graph
equations for the individual maps. -/

noncomputable section
open Set Metric Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Elimination
open Components Geometric Phase

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → ℂ → ℂ} {I J : Set ℂ}
    [CompactSpace I] {r : RegularSystem g I J} {s : Presentation r.inner K}
    {f : Angles.Readout ℂ K} {p : Process A}

theorem Seed.equality (letters : Seed g I) (hp : p.Positive)
    (conn : IsPreconnected I) (moves : Avoid.Moving r.inner)
    (standard : Distortion.Standard f s) (thin : s.ratio p < Fintype.card K)
    (sampling : FiniteAngles p s f) : rateOf r.inner p = s.projectionEntropy p := by
  obtain ⟨U,op,inside,sub,all⟩ := letters.extension r conn
  exact (all.differences r op inside sub).equality op inside sub hp conn moves standard thin sampling

theorem Letters.equality (letters : Letters g I) (hp : p.Positive)
    (conn : IsPreconnected I) (moves : Avoid.Moving r.inner)
    (standard : Distortion.Standard f s) (thin : s.ratio p < Fintype.card K)
    (sampling : FiniteAngles p s f) : rateOf r.inner p = s.projectionEntropy p := by
  have live : I.Nonempty := ⟨_,(s.point (Classical.arbitrary _)).property⟩
  obtain ⟨c,R,_,pos,inside,_⟩ := Growth.disk r live
  have near : ∀ᶠ y in 𝓝 c, y ∈ I := mem_of_superset (ball_mem_nhds c pos) inside
  have seed : Seed g I := ⟨c,inside (mem_ball_self pos),I,letters,
    (near.filter_mono nhdsWithin_le_nhds).frequently⟩
  exact seed.equality hp conn moves standard thin sampling

end CutOverlaps.Elimination
