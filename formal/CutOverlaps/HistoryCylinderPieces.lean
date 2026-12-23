import CutOverlaps.HistoryCylinderBudget
import CutOverlaps.HistoryBridgeWords
import CutOverlaps.PacketGainReuseOriginal

/-! Work with actual products, allowing repeated spellings. Use
the same zero extension only for values, never for differentiation. -/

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

def line (U : Piece G) (x : ℝ) : ℝ :=
  if h : x ∈ seg then (U.act ⟨x,h⟩ : ℝ) else 0

theorem line_apply (U : Piece G) (hx : x ∈ seg) :
    line U x = (U.act ⟨x,hx⟩ : ℝ) := dif_pos hx

theorem line_maps (U : Piece G) : MapsTo (line U) seg seg := by
  intro x hx
  rw [line_apply U hx]
  exact (U.act ⟨x,hx⟩).property

theorem line_join (U V : Piece G) (hx : x ∈ seg) :
    line (U.join V) x = line U (line V x) := by
  rw [line_apply _ hx,line_apply V hx,line_apply U (V.act ⟨x,hx⟩).property]
  rfl

theorem agrees {f : ℝ → ℝ} (h : Extends U.act f) :
    EqOn (line U) f seg := by
  intro x hx
  rw [line_apply _ hx]
  exact h.agrees ⟨x,hx⟩

theorem continuous (U : Piece G) : ContinuousOn (line U) seg := by
  obtain ⟨f,h⟩ := G.extends_product U.value.property
  have c : ContinuousOn f seg := fun x hx => (h.diff _ hx).continuousAt.continuousWithinAt
  exact c.congr (agrees (U := U) h)

private theorem lower {n : ℕ} {g : LipEnd unitInterval}
    (h : g ∈ G.family.system.maps n) (x y : unitInterval) :
    G.lo^n * dist x y ≤ dist (g • x) (g • y) := by
  induction n generalizing g x y with
  | zero =>
    have eq : g = 1 := Finset.mem_one.mp (by simpa only [System.maps,pow_zero] using h)
    simp [eq]
  | succ n ih =>
    obtain ⟨a,ha,i,rfl⟩ := PacketGain.last_letter h
    rw [pow_succ,mul_assoc,mul_smul,mul_smul]
    exact (mul_le_mul_of_nonneg_left (G.lower i x y) (pow_nonneg G.lo_pos.le _)).trans
      (ih ha _ _)

theorem bounds (U : Piece G) (hx : x ∈ seg) (hy : y ∈ seg) :
    G.lo^U.length * |x-y| ≤ |line U x - line U y| ∧
      |line U x - line U y| ≤ G.hi^U.length * |x-y| := by
  let a : unitInterval := ⟨x,hx⟩
  let b : unitInterval := ⟨y,hy⟩
  rw [line_apply _ hx,line_apply _ hy,←Real.dist_eq,←Real.dist_eq]
  exact ⟨lower U.value.property a b,(LipEnd.dist_le U.value.val a b).trans
    (mul_le_mul_of_nonneg_right (G.family.system.scale_bounds U.value.property).2 dist_nonneg)⟩

theorem gap_lower (U : Piece G) : G.lo^U.length ≤ |gap (line U)| := by
  simpa only [gap,sub_zero,abs_one,mul_one] using (bounds U one zero).1

theorem span (U : Piece G) (x) (hx : x ∈ seg) (y) (hy : y ∈ seg) :
    |line U x - line U y| ≤ G.hi^U.length := by
  refine (bounds U hx hy).2.trans (mul_le_of_le_one_right
    (pow_nonneg G.family.hi_nonneg _) ?_)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hy.1).trans hx.2,
    (sub_le_self _ hx.1).trans hy.2⟩

end CutOverlaps.History.Cylinder
