import CutOverlaps.HistoryCylinderReport
import CutOverlaps.HistoryMarkerReal
import CutOverlaps.HistoryJetHalo

/-! A single chosen generator supplies every repeated contraction,
including orientation-reversing contractions. -/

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

variable {i : σ} {m : ℕ} {h C : MarkerChart seg} {c : ℝ}

private theorem anchor_mem (G : Generators σ) (i : σ) (m : ℕ) :
    G.letter i ^ m ∈ G.family.system.maps m := by
  induction m with
  | zero => rw [pow_zero]; exact (Piece.empty G).value.property
  | succ m ih =>
    rw [pow_succ]
    exact Markers.extend _ ih (G.mem_letters.mpr ⟨i,rfl⟩)

def anchor (G : Generators σ) (i : σ) (m : ℕ) : Piece G :=
  ⟨m,G.letter i ^ m,anchor_mem G i m⟩

theorem anchor_rule (eq : ∀ x ∈ seg, h.C (G.map i x) = c * h.C x)
    (m : ℕ) (hx : x ∈ seg) :
    h.C (line (anchor G i m) x) = c^m * h.C x := by
  induction m with
  | zero =>
    rw [line_apply _ hx,pow_zero,one_mul]
    rfl
  | succ m ih =>
    have step : line (anchor G i (m+1)) x = G.map i (line (anchor G i m) x) := by
      rw [line_apply _ hx,line_apply _ hx]
      change ((G.letter i ^ (m+1) • (⟨x,hx⟩ : unitInterval) : unitInterval) : ℝ) = _
      rw [pow_succ',mul_smul]
      rfl
    rw [step,eq _ (line_maps _ hx),ih,pow_succ',mul_assoc]

def prefixMap (A D B W : Piece G) := ((A.join D).join B).join W

def input (W D : Piece G) := line (W.join D)

theorem anchored (eq : ∀ x ∈ seg, h.C (G.map i x) = c * h.C x) {B : Piece G}
    (mark : ∀ t : unitInterval, C.C t = h.C (B.act t)) {A : Piece G} {f : ℝ → ℝ}
    (spelling : Extends A.act f) (W : Piece G) (m : ℕ) :
    let D := anchor G i m
    EqOn (line ((prefixMap A D B W).join D))
      (Scaled.read (f ∘ h.L) (c^m) (C.C ∘ input W D)) seg := by
  intro D t ht
  let y := input W D t
  have hy : y ∈ seg := line_maps _ ht
  have mem := line_maps B hy
  have rep : line ((prefixMap A D B W).join D) t = line ((A.join D).join B) y := by
    rw [show y = line (W.join D) t from rfl,←line_join _ _ ht]
    rw [line_apply _ ht,line_apply _ ht]
    rfl
  have cy : C.C y = h.C (line B y) := by
    rw [line_apply B hy]
    exact mark ⟨y,hy⟩
  have law := anchor_rule eq m mem
  change h.C (line D (line B y)) = _ at law
  change _ = f (h.L (c^m * C.C y))
  rw [rep,line_join _ _ hy,line_join _ _ mem,cy,←law,h.left (line_maps _ mem)]
  exact agrees spelling (line_maps _ mem)

end CutOverlaps.History.Cylinder
