import CutOverlaps.HistoryCylinderAnchor
import CutOverlaps.HistoryBridgePrepared

/-! Lift a relative report for two actual words to the marker
coordinates, and hence to one deterministic decoder transition. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet Scaled
open Phase (period period_pos)
open DistinctPressure Pressure Pressure.Interval PacketGain
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {x y : ℝ} {U V : Piece G}
variable {s d D m n b : ℕ} {i : σ} {h : MarkerChart seg} {z c r L : ℝ}
    {k : ℕ → ℕ} {C : Fin s → MarkerChart seg} {B : Fin s → Piece G}

def encoded (A a B W : Piece G) := (prefixMap A a B W).join a

def precise (U V : Piece G) (N : ℕ) : Prop :=
  ∀ t ∈ seg, |line U t - line V t| ≤ period N

def close (U V : Piece G) (ε : ℝ) : Prop :=
  ∀ t ∈ seg, |line U t - line V t| ≤ ε * |gap (line V)|

theorem shape_words (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (h : MarkerChart seg) (hz : z ∈ seg) (center : h.C z = 0) (D : ℕ) :
    ∃ R K : ℝ, 0 < R ∧ 1 ≤ K ∧ ∀ A : Piece G,
      ∃ f : ℝ → ℝ, Extends A.act f ∧ Shape (f ∘ h.L) R K D := by
  obtain ⟨a,pa,⟨data⟩,reg⟩ := Jet.enlarge G hol
  obtain ⟨R,K,p,k,all⟩ := Scaled.shapes data pa reg h hz center D
  refine ⟨R,K,p,k,fun A => ?_⟩
  obtain ⟨w,hw⟩ := PacketGain.spelling A.value.property
  exact ⟨_,hw,all _ w⟩

theorem step {E N : ℕ} (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (hz : z ∈ seg) (center : h.C z = 0)
    (eq : ∀ x ∈ seg, h.C (G.map i x) = c * h.C x)
    (mark : ∀ j, ∀ t : unitInterval, (C j).C t = h.C ((B j).act t))
    (big : 1 ≤ L) (ch : ∀ j, Chart (C j) L)
    (speed : Speed (fun m => c^k m) d D E N) (hd : 0 < d) (le : d ≤ D) (pr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      let a := anchor G i (k m)
      ∀ (j : Fin s) (A A' U V : Piece G),
        Tag ((C j).C ∘ input U a) ((C j).C ∘ input V a) δ →
        close (encoded A a (B j) U) (encoded A' a (B j) V) (period ((N+1)*m)) →
        Recovery.Link (C j) d D r (period (E*m)) (period (N*m)) (input U a) (input V a) := by
  obtain ⟨R,K,p,large,words⟩ := shape_words hol h hz center D
  obtain ⟨δ,pos,ok⟩ := Scaled.prepared speed hd le p large big pr
  refine ⟨δ,pos,?_⟩
  filter_upwards [ok] with m hm
  intro a j A A' U V tag report
  obtain ⟨f,hf,left⟩ := words A
  obtain ⟨g,hg,right⟩ := words A'
  have run := anchored eq (mark j) hf U (k m)
  have run' := anchored eq (mark j) hg V (k m)
  refine hm (ch j) (line_maps _) (line_maps _) left right tag ?_
  intro t ht
  rw [←run ht,←run' ht,←same_gap run']
  exact report _ ht

end CutOverlaps.History.Cylinder
