import CutOverlaps.SiteTaylor

/-! Convert a single-site Taylor estimate into the actual
angular list at the retained small linear scale. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Guarded
open Components Angles Phase Geometric TestGeometry

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} [CompactSpace I] {s : Presentation r.inner K}
    {z : I} {D γ κ t : ℝ} {p : Process A} {f : Angles.Readout 𝕜 K}
    {k T m n L j B M : ℕ} {e : Exponents D (Fintype.card K)}
    (w : AngularDraw p s f e.δ κ T k m L)
    (bands : Bands f s (Distortion.rank (l := w.l) g z) L B)
    (pk : 0 < κ)
    (ready : Budget e γ (tileCost K B) (tileDegree K) L n)

def run (z : I) (w : AngularDraw p s f e.δ κ T k m L)
    (bands : Bands f s (Distortion.rank (l := w.l) g z) L B)
    (pk : 0 < κ) (ready : Budget e γ (tileCost K B) (tileDegree K) L n) :
    Draw p w.cuts k w.event m w.l e.β :=
  (((w.dyadic e).sample z bands).draw ready.positive).draw w.measurable
    (pk.trans_le w.mass) ready

theorem list_at (profile : Profile p s.coding L (e.d*L) e.β)
    (pt : 0 ≤ t) (slope : Fintype.card K * t ≤ e.τ)
    {u v : Word A n} {H : Word A m} (high : B*L ≤ j)
    (estimate : Taylor s w.label 0 M u H v (Distortion.rank g z) j L B t) :
    (run z w bands pk ready).ListedCells s.coding 0 M u H
      (profile.children (mul_pos e.dpos (Nat.cast_pos.mpr ready.positive))
        (fun G => j-Distortion.rank g z G)) v (tolerance (γ*n)) := by
  let V := (Finset.range (B*L+1)).image (fun i => j-i)
  have levels : V.card ≤ B*L+1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have cost := local_tiles levels pt slope ready.positive
  refine Packing.lists (s := run z w bands pk ready) (estimate.packing bands high)
    profile _ V ?_ (ready.pay _ cost)
  intro G
  exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le
    (bands.levels G)),rfl⟩

end CutOverlaps.Guarded
