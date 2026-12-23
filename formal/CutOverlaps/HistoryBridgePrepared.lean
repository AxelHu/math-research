import CutOverlaps.HistoryBridgeLimits

/-! A real, unsigned error tolerance and a signed multiplier.
No lower bound on the shortest outer word enters this choice. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}
open DistinctPressure Metric
variable {C : MarkerChart seg} {X Y : ℝ → ℝ}
open Phase

theorem prepared {q : ℕ → ℝ} {E N : ℕ} (speed : Speed q d D E N)
    (hd : 0 < d) (le : d ≤ D) (p : 0 < R) (k : 1 ≤ K) (l : 1 ≤ L)
    (pz : 0 < z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      ∀ {C : MarkerChart seg} {X Y F G : ℝ → ℝ}, Chart C L →
      MapsTo X seg seg → MapsTo Y seg seg → Shape F R K D → Shape G R K D →
      Tag (C.C ∘ X) (C.C ∘ Y) δ →
      Tracks F G (q m) (C.C ∘ X) (C.C ∘ Y) (period ((N+1)*m)) →
      Recovery.Link C d D z (period (E*m)) (period (N*m)) X Y := by
  have b : 1 ≤ ratio K := by
    unfold ratio
    nlinarith
  obtain ⟨r,M,pr,sub,big,cmp⟩ := comparison p k b D
  obtain ⟨δ,pos,all⟩ := choose speed K l big pr pz
  refine ⟨δ,pos,?_⟩
  filter_upwards [all] with m a
  intro C X Y F G c loc loc' f g tag err
  have hu : Input (C.C ∘ X) L := fun _ hx => c.val _ (loc hx)
  have hv : Input (C.C ∘ Y) L := fun _ hx => c.val _ (loc' hx)
  have bound := a.room.trans sub
  have sizes := scales f g a.pos hu hv bound tag.live (tag.ratio a.tag) err a.small
  have near := (align f g hu hv bound err a.small sizes).trans
    (mul_le_mul_of_nonneg_right a.shift g.live.le)
  obtain ⟨H,sol⟩ := cmp f g sizes near
  exact link hd le g sol pr sub c loc loc' a.pos a.unit a.room a.nn a.tag a.scale a.tiny
    a.coef a.upper a.approx a.bound tag err

end CutOverlaps.History.Scaled
