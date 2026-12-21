import CutOverlaps.GridTube

/-! The exponent of the ball mass at all dyadic radii, pulled
back to the stationary path space. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells Information

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

omit [CompactSpace I] [Nonempty A] [Fintype A] [MeasurableSingletonClass A]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem balls_positive :
    ∀ᵐ x ∂p.law, ∀ L, 0 < p.law.real (s.nearBall x L) := by
  apply ae_all_iff.mpr
  intro L
  filter_upwards [Angles.live_ae p.law (s.coding.cell 0 (L+2))] with x pos
  exact pos.trans_le (measureReal_mono (s.fine_inside x L))

include d live sub in
theorem dyadic_balls :
    ∀ᵐ x ∂p.law, Tendsto (fun L : ℕ => bits (p.law.real (s.nearBall x L)) / L)
      atTop (𝓝 (s.ratio p)) := by
  apply almost_limit
  · intro t lt
    obtain ⟨a,ta,low⟩ := exists_between lt
    filter_upwards [s.grid_point_lower d live sub p low,
      s.tube_price p s.on_core (sub_pos.mpr ta),s.balls_positive p] with x hx hm hp
    filter_upwards [hx,hm] with L h k
    have grow := bit_order (hp L)
      (measureReal_mono (s.tube_contains L ((s.coding.cell 0 L).mem x)))
    rw [surprise,one_score] at h
    linarith only [grow,h,k]
  intro t gt
  obtain ⟨a,high,at'⟩ := exists_between gt
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*a/(t-a)))
  filter_upwards [s.grid_point_upper d live sub p high,
    ae_all_iff.mpr (fun L => Angles.live_ae p.law (s.coding.cell 0 L))] with x hx alive
  obtain ⟨N,ready⟩ := eventually_atTop.1 hx
  filter_upwards [big,eventually_ge_atTop N] with L le ge
  have h := ready (L+2) (by omega)
  rw [surprise,one_score,Nat.cast_add,Nat.cast_ofNat] at h
  have upper := bit_order (alive (L+2)) (measureReal_mono (s.fine_inside x L))
  linarith only [upper,h,(div_le_iff₀ (sub_pos.mpr at')).mp le]

end CutOverlaps.Phase.Presentation
