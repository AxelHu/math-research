import CutOverlaps.PacketGainFreshPlan
import CutOverlaps.PacketGainFreshAgree

/-! Normalize a cell of reported candidates by any one of its
actual maps. All test premises use distances on the interval and
are independent of that normalization. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Probe Phase Decision
namespace Probe
variable {Ω I Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [Fintype I] [Nonempty I] [Fintype Γ] [MeasurableSingletonClass Γ]
    {γ : Measure Γ} {ν : Measure unitInterval} {μ : Measure Ω}
    {W H O Q F : Cells Ω} {code : Ω → I}
    {lo hi N V B : ℕ} {C L b δ ω β : ℝ}
    (D : Distortion.Data G.map Line.segment)
    {s : Sampling μ (W.pair H) γ ν β} {g : Gate G.map s.screen.label N V C}
    {T : Set Ω} {J : Γ → Piece G}


def eval (u : Piece G) (J : Γ → Piece G) (z : Γ × unitInterval) : ℝ :=
  u.wordFun ((J z.1).wordFun z.2)

theorem upper_width (u : Piece G) : u.width ≤ 1 :=
  u.width_le.trans (G.family.system.scale_le_one u.value.property)

def site_real (u : I → Piece G) (x : Ω) (hx : x ∈ T)
    (distortion : 2*D.maximum ≤ C)
    (start : V+N ≤ lo) (order : lo ≤ hi)
    (short : ω ≤ (u (code x)).width)
    (small : 4*δ ≤ ω) (narrow : δ ≤ ω*period lo)
    (paid : (2*Fintype.card I)*C*b ≤ ω*period hi*period N)
    (forecasts : ∀ i, g.act i = (J i).wordFun)
    (near : ∀ y ∈ T, ∀ z ∈ T, ∀ t, dist ((u (code y)).act t) ((u (code z)).act t) ≤ δ)
    (res : ∀ y ∈ T, ∀ z ∈ T,
      dist ((u (code y)).act 0) ((u (code z)).act 0) ≤ period hi → z ∈ Q.atPoint y)
    (localize : ∀ y ∈ T, ∀ z ∈ T, ω * mesh I hi ≤
      dist ((u (code z)).act 0) ((u (code y)).act 0) →
      Localized (u (code z)).wordFun (u (code y)).wordFun L)
    (observed : ∀ y ∈ T, ∀ z ∈ T, z ∈ O.atPoint y →
        (s.sample z).1 = (s.sample y).1 ∧
        dist (eval (u (code y)) J (s.sample y)) (eval (u (code z)) J (s.sample z)) < b) :
    Site s g Subtype.val Q O T code L := by
  let p := u (code x)
  have span : ∀ i ∈ code '' T, ∀ j ∈ code '' T,
      ∀ z, dist ((u i).act z) ((u j).act z) ≤ δ := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    exact near y hy z hz
  have scale : δ ≤ p.width * period lo := narrow.trans
    (mul_le_mul_of_nonneg_right short (period_pos lo).le)
  have cost : (2*Fintype.card I)*C*b ≤ p.width * period hi * period N := paid.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right short (period_pos hi).le)
      (period_pos N).le)
  have live : ∀ i ∈ code '' T, ∀ j ∈ code '' T,
      p.width * mesh I hi ≤ dist ((u j).act 0) ((u i).act 0) →
      Localized (u j).wordFun (u i).wordFun L := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ gap
    exact localize y hy z hz ((mul_le_mul_of_nonneg_right short (mesh_pos (I := I) hi).le).trans gap)
  let p₀ := plan D u (code x) (Set.mem_image_of_mem _ hx) distortion span
    (small.trans short) scale cost live
  refine ⟨lo,hi,b,start,order,p₀,?_,?_⟩
  · intro y hy z hz close
    apply res y hy z hz
    rw [dist_comm,at_zero _ _ _ p]
    exact (mul_le_mul_of_nonneg_left close p.width_pos.le).trans
      (mul_le_of_le_one_left (period_pos hi).le (upper_width p))
  intro y hy z hz same
  obtain ⟨first,second⟩ := observed y hy z hz same
  refine ⟨first,?_⟩
  change dist ((u (code y)).wordFun (g.act (s.sample y).1 (s.sample y).2))
    ((u (code z)).wordFun (g.act (s.sample z).1 (s.sample z).2)) < b
  rw [forecasts,forecasts]
  exact second

end Probe
end DistinctPressure.PacketGain
