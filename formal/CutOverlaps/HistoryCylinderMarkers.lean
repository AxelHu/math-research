import CutOverlaps.HistoryCylinderSelect

/-! The fixed marker words can be chosen at every sufficiently
large common length. Their precision is independent of row size. -/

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

def Selected (a : ℕ → Piece G) (B : Fin s → Piece G) (b E : ℕ) : Prop :=
  ∀ H : ℕ, ∃ F : ℕ, ∀ᶠ m in atTop, Nonempty (Window (a m) B m b E H F)

theorem markers (G : Generators σ)
    (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (moves : ¬ ∃ x ∈ seg, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map) (i : σ)
    (growth : ∃ p : ℕ, ∀ᶠ m in atTop, m ≤ p*k m)
    (s b E : ℕ) :
    ∀ᶠ ℓ : ℕ in atTop, ∃ B : Fin s → Scale.Support G.family.system (ℓ+1),
      Function.Injective B ∧
      Selected (fun m => anchor G i (k m)) (fun j => ⟨ℓ+1,B j⟩) b E := by
  obtain ⟨z,h,hz,_,center,eq,family⟩ := Markers.real_markers G hol moves np i
  obtain ⟨P,wide⟩ := length_gap G b
  let M := max E P
  have widths (N : ℕ) (U : Piece G) (len : U.length ≤ b*N) :
      period (M*N) ≤ |gap (line U)| :=
    (Jet.anti (Nat.mul_le_mul_right N (le_max_right E P))).trans (wide _ _ len)
  have slope := (Markers.interval G hol).slope i z hz
  obtain ⟨d,hd,orders⟩ := speed growth slope.1 slope.2 (M+1)
  filter_upwards [family d s] with ℓ ok
  obtain ⟨B,C,mark,inj,_,identify⟩ := ok
  refine ⟨B,inj,?_⟩
  obtain ⟨n,L,det⟩ := identify (Recovery.order s s) (Recovery.unique le_rfl)
    (fun j => (Recovery.entries le_rfl j).mpr j.isLt)
  have detects : Recovery.Detects C d n L := det
  obtain ⟨D,le,width⟩ := orders (Recovery.fine n M)
  exact windows (B := fun j => ⟨ℓ+1,B j⟩) hol hz center eq mark widths
    detects hd le (le_max_left E P) growth width

end CutOverlaps.History.Cylinder
