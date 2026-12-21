import CutOverlaps.SiteTiles

/-! Choose every child partition before the rival is
specified. No union bound over spelling products occurs. -/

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

variable {R q v : ℕ} {a b u C : ℝ} {d : Distortion.Data g I}

theorem listed (profile : Profile p s.coding L (e.d*L) e.β)
    (pt : 0 ≤ t) (thin : t ≤ 1) (slope : Fintype.card K * t ≤ e.τ)
    (cs : Constants d C) (tiny : 4*C*period L ≤ 1) (budget : Amplitude.finalCost C ≤ B)
    (cost : d.C^(n+m) ≤ (2:ℝ)^v) (fine : 2*(R*n)+v ≤ M)
    (size : d.C^m*tolerance ((b-a)*n) ≤ period ((B+2)*L))
    (slack : 8*C*tolerance (t*L) ≤ tolerance (γ*n))
    (long : 4*period n ≤ tolerance (γ*n)) {H : Fin q → Word A m}
    (found : Witness r z R n u C H) :
    Listed s p z R n u a b γ (run z w bands pk ready) H M := by
  intro h lo hi x retained
  let j (i : Fin q) := location g z n x (H i) h
  let level (i : Fin q) (G : Word A w.l) := j i - Distortion.rank g z G
  have pos : 0 < e.d*L := mul_pos e.dpos (Nat.cast_pos.mpr ready.positive)
  refine ⟨fun i => profile.children pos (level i),?_⟩
  intro y same far near
  obtain ⟨i,low,est⟩ := found x y same (separated long lo far)
  have room := band (H i) retained cost size lo hi
  have enough : B*L ≤ j i := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans room.early
  have taylor := at_witness (H i) cs cost fine bands.levels thin tiny slack budget w.tight
    room ((period_pos _).trans lo).le low est far near
  exact ⟨i,list_at w bands pk ready profile pt slope enough taylor⟩

end CutOverlaps.Guarded
