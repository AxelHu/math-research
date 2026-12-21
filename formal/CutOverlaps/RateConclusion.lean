import CutOverlaps.Sampling

/-! End of the non-affine rate argument. The target entropy rate
is computed from exact monoid products. No rate of convergence is
needed for the exterior information, the tree profile or the
coarse-report approximation. -/

noncomputable section
open MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A M : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Monoid M]

theorem rate_le (f : A → M) (p : Process A) (hp : p.Positive) (S : ℝ)
    (data : ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ d : Sampling p η,
      ∀ᶠ a : ℕ in atTop, Nonempty (Stage f S d a)) :
    rateOf f p ≤ S := by
  apply common_rate (Fintype.card_pos (α := A)) (rate_limit f p)
  filter_upwards [data,self_mem_nhdsWithin] with η hd hη
  obtain ⟨d,h⟩ := hd
  let err := fun a => d.err a + exteriorInfo p (a*d.h) / ((a*d.h:ℕ):ℝ)
  have ec : Tendsto err atTop (𝓝 0) := by
    have z := d.negligible.add ((out p).comp (progression d.positive))
    rwa [zero_add] at z
  have hc : 0 < d.c := (Nat.succ_pos d.K).trans_le d.scale
  refine ⟨d.h,d.c,d.C,p.law.real d.Gᶜ,d.profile,err,d.positive,hc,d.small,d.decay,ec,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with a ha pos
  obtain ⟨stage⟩ := ha
  exact stage.entropy_bound hp hη pos

end CutOverlaps
