import CutOverlaps.SiteLaws

/-! Simultaneous choice of the angular experiment and the
spatial resolution. The latter is unconstrained by the
information argument. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Guarded
open Components Angles Phase Geometric TestGeometry

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} [CompactSpace I] {s : Presentation r.inner K}
    {z : I} {D γ κ t : ℝ} {p : Process A} {f : Angles.Readout 𝕜 K}
    {k T m n L j B M : ℕ} {e : Exponents D (Fintype.card K)}

variable {R q : ℕ} {δ a b u C h : ℝ} {d : Distortion.Data g I}
    {H : Fin q → Word A m}

theorem calendar (profile : UniformProfile p s.coding D)
    (pd : 0 < δ) (length : T*δ < h) (gap : a < b)
    (room : ((B+2:ℕ):ℝ)*δ < (b-a)/2)
    (slack : γ < t*δ) (unit : γ < 1) (feeRoom : γ ≤ e.margin*δ)
    (pt : 0 ≤ t) (thin : t ≤ 1) (slope : Fintype.card K * t ≤ e.τ)
    (cs : Constants d C) (budget : Amplitude.finalCost C ≤ B)
    (bands : ∀ l L : ℕ, l ≤ T*L → 0 < L →
      Bands f s (Distortion.rank (l := l) g z) L B)
    (found : ∀ᶠ n : ℕ in atTop, Witness r z R n u C H)
    (pk : 0 < κ) (samples : ∀ᶠ L : ℕ in atTop, ∀ m : ℕ,
      Nonempty (AngularDraw p s f e.δ κ T k m L)) :
    ∀ᶠ n : ℕ in atTop, ∃ q : Trial p k m κ e.β, Suitable s p z R n u a b γ h H q := by
  have inc := Signal.diverge pd
  have large := inc.eventually (listing_budget e (tileCost K B) (tileDegree K))
  have short := scale_width m pd length
  have early := scale_span d B m gap pd room
  have tiny := inc.eventually (mesh_eventually (a := 4*C) zero_lt_one)
  have profile' := inc.eventually (profile.eventual e)
  have paid := thin_enough (zero_le_one.trans cs.big) pt slack
  filter_upwards [large,short,early,tiny,profile',paid,found,inc.eventually samples,
    Anchor.absorb unit 4] with n all brief enough small grid cap witness supply late
  obtain ⟨w⟩ := supply m
  have ready := all n γ (fee e.margin_pos.le feeRoom n)
  have bounds := bands w.l _ w.width ready.positive
  obtain ⟨v,cost⟩ := pow_unbounded_of_one_lt (d.C^(n+m)) (by norm_num : (1:ℝ) < 2)
  have long : 4*period n ≤ tolerance (γ*n) := by simpa only [period,one_mul] using late
  refine ⟨⟨w.cuts,w.event,w.l,2*(R*n)+v,run z w bounds pk ready,w.mass⟩,?_,?_⟩
  · exact (Nat.add_le_add_left w.width m).trans brief
  exact listed w bounds pk ready grid pt thin slope cs small budget cost.le le_rfl
    enough cap long witness

end CutOverlaps.Guarded
