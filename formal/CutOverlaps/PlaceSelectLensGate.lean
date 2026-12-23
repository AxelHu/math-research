import CutOverlaps.PlaceSelectLensCompare
import CutOverlaps.PlaceSelectLensCard
import CutOverlaps.PlaceSelectLensTail
import CutOverlaps.PlaceSelectLensCover

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles

variable {Γ Y X : Type*} {tail : Y → ℂ} {J P G H : List A}
    {C L W M u δ ρ : ℝ} {N b k T lo hi : ℕ}

local notation "run" => RealMultipliers.word φ


variable [MeasurableSpace Γ] {label : Cells Γ}

/-- A grouped derivative experiment. Only its actual words, a bound
on their losses and the diameter within each coarse label enter here. -/
structure Gate (φ : A → ℂ → ℂ) (I : Set ℂ) (label : Cells Γ) (N T : ℕ) (C : ℝ) where
  word : Γ → List A
  level : Γ → ℕ
  high : ∀ g, level g ≤ T
  scale : ∀ g, ∀ y ∈ I, comparable C ‖deriv (RealMultipliers.word φ (word g)) y‖ (period (level g))
  near : ∀ g h, h ∈ label.atPoint g →
    ∀ y ∈ I, dist (RealMultipliers.word φ (word g) y) (RealMultipliers.word φ (word h) y) ≤ period N

namespace Gate

variable (q : Gate φ I label N T C)

def forecast (tail : Y → ℂ) (P : List A) (g : Γ) (y : Y) := run P (run (q.word g) (tail y))

def read (tail : Y → ℂ) (y : Y) (g : Γ) := deriv (run (q.word g)) (tail y)

def size (k : ℕ) (g : Γ) := period (k-q.level g)

theorem size_le (room : T+N ≤ k) (g : Γ) : q.size k g ≤ period N := by
  have := q.high g
  exact TestGeometry.mesh_mono (show N ≤ k-q.level g by omega)

theorem size_eq (room : T+N ≤ k) (g : Γ) :
    q.size k g * period (q.level g) = period k := by
  have := q.high g
  rw [size,← period_sum,Nat.sub_add_cancel (by omega)]

theorem extent (pc : 0 ≤ C) {y : Y} (hy : tail y ∈ I)
    (g : Γ) : |radial (q.read tail y g)| ≤ 2*C+T := by
  have v := Probe.radial_scaled (x := ‖q.read tail y g‖) pc (k := q.level g)
    (by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact q.scale g _ hy)
  rw [radial,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at v
  exact v.trans (add_le_add le_rfl (Nat.cast_le.mpr (q.high g)))

theorem measure_read [MeasurableSpace Y] (meas : Measurable tail) (g : Γ) :
    Measurable (fun y => q.read tail y g) :=
  (measurable_deriv _).comp meas

end Gate

def point (a : X → List A) (s : ℝ) (x : X) := run (a x) 0 / s

theorem point_gap (a : X → List A) (i j : X) {s : ℝ} (pos : 0 < s) :
    dist (run (a j) 0) (run (a i) 0) =
      s * dist (point (φ := φ) a s i) (point (φ := φ) a s j) := by
  rw [dist_comm,point,point,dist_eq_norm,dist_eq_norm,← sub_div,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,mul_div_cancel₀ _ pos.ne']

structure Local (φ : A → ℂ → ℂ) (I : Set ℂ) (J P : List A) (C L : ℝ) : Prop where
  bounds : ∀ y ∈ I, comparable C (dist (RealMultipliers.word φ J y) (RealMultipliers.word φ P y)) (dist (RealMultipliers.word φ J 0) (RealMultipliers.word φ P 0))
  close : ∀ y ∈ I, ∀ z ∈ I, ‖(RealMultipliers.word φ J y - RealMultipliers.word φ P y) - (RealMultipliers.word φ J z - RealMultipliers.word φ P z)‖ ≤
    L*dist y z*‖RealMultipliers.word φ J y-RealMultipliers.word φ P y‖

structure Family [Fintype X] (φ : A → ℂ → ℂ) (I : Set ℂ) (U : Set X)
    (C L ρ : ℝ) (lo hi N : ℕ) where
  maps : X → List A
  norm : ℝ
  positive : 0 < norm
  slope : ∀ i ∈ U, ∀ y ∈ I, comparable C ‖deriv (RealMultipliers.word φ (maps i)) y‖ norm
  narrow : spans (point (φ := φ) maps norm) U lo
  accuracy : (2*Fintype.card X)*C*ρ ≤ norm*period hi*period N
  localized : ∀ i ∈ U, ∀ j ∈ U, mesh X hi ≤
    dist (point (φ := φ) maps norm i) (point (φ := φ) maps norm j) →
    Local φ I (maps j) (maps i) C L

end Lens

end CutOverlaps.History.Sets
