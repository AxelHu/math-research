import CutOverlaps.SiteCalendar

/-! The only input besides the finite angular experiments is
deterministic interpolation of differences across finitely
many sites. No entropy or test hypotheses are attached to
this interpolation. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Guarded
open Components Angles Phase Geometric TestGeometry

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} [CompactSpace I] {s : Presentation r.inner K}
    {z : I} {p : Process A} {f : Angles.Readout 𝕜 K}

theorem from_angles (d : Distortion.Data g I)
    (standard : Distortion.Standard f s) (thin : s.ratio p < Fintype.card K)
    (angles : FiniteAngles p s f) (witnesses : Witnesses r z) : Plans s p z := by
  have live : I.Nonempty := ⟨_,z.property⟩
  have pos := s.lyapunov_positive d live (Subset.refl _) p
  have nn : 0 ≤ s.ratio p := div_nonneg (s.projection_bounds p).1 pos.le
  have profile := s.entropy_profile d live (Subset.refl _) p
  obtain ⟨e⟩ := choose_exponents nn thin
  obtain ⟨κ,pk,T,k,samples⟩ := angles.angular _ e.loss
  obtain ⟨B₀,all⟩ := d.bands s (Subset.refl _) z.property standard T
  obtain ⟨t,pt,low,slope,_⟩ := layer_price (A := A) (Fintype.card K) e 1
  apply plans
  intro R pr u a b pu lu lt gap
  obtain ⟨q,m,H,M,big,found⟩ := witnesses R pr u pu lu
  obtain ⟨C,high,cs⟩ := constants d big
  obtain ⟨v,cost⟩ := exists_nat_gt (Amplitude.finalCost C)
  let B := max v B₀
  have budget : Amplitude.finalCost C ≤ B := cost.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  obtain ⟨h,δ,γ,ph,extent,pd,length,room,pg,unit,slack,feeRoom⟩ :=
    Guarded.slopes e T B lt gap pos pt
  refine ⟨q,m,k,H,κ,γ,e.β,h,pk,pg,e.hit,e.small,ph,extent,?_⟩
  exact calendar profile pd length gap room slack unit feeRoom pt.le low slope cs budget
    (all B (le_max_right _ _)) (found.mono fun _ w => w.mono high) pk samples

theorem compressed (d : Distortion.Data g I) (hp : p.Positive)
    (moves : Avoid.Moving r.inner) (standard : Distortion.Standard f s)
    (thin : s.ratio p < Fintype.card K) (angles : FiniteAngles p s f)
    (witnesses : Witnesses r z) : OrdinaryReports r.inner p (s.projectionEntropy p) :=
  plan_ordinary s d p hp moves (from_angles d standard thin angles witnesses)

end CutOverlaps.Guarded
