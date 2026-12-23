import CutOverlaps.HistoryGuardPower
import CutOverlaps.PacketGainMetric
import CutOverlaps.PacketGainSplitWitness

/-! One fixed finite support per position, with the actual uniform
metric on distinct restricted products. Only the scale changes. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open DistinctPressure.PacketGain.Guarding CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior.Analytic
open Components Phase
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {n m d l k u t M : ℕ}
    {r : Atlas G} (z : r.Reserve)

structure Target (G : Generators σ) (M n : ℕ) (Y : Type*) [Fintype Y] where
  length : ℕ
  positive : 0 < length
  short : length ≤ 2*n
  word : Y → Scale.Support G.family.system length
  unique : Function.Injective word
  card : Fintype.card Y ≤ M^n

namespace Target
variable {Y : Type*} [Fintype Y] (a : Target G M n Y)

def piece (x : Y) : Piece G := ⟨a.length,a.word x⟩

def uniform (x : Y) : C(unitInterval,ℝ) :=
  ⟨fun y => ((a.piece x).act y : ℝ),continuous_evaluate (a.word x).val⟩

theorem injective : Function.Injective a.uniform := by
  intro x y eq
  apply a.unique
  apply Subtype.ext
  apply LipEnd.extensional.mpr
  intro t
  exact Subtype.ext (ContinuousMap.ext_iff.mp eq t)

abbrev metric : MetricSpace Y := MetricSpace.induced a.uniform a.injective inferInstance

def tag (v : ℕ) (x : Y) : Y :=
  letI := a.metric
  Scale.label (period v / (M:ℝ)^n) x

def embed : Y ↪ Fin (M^n) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using a.card))

def code (v : ℕ) (x : Y) := a.embed (a.tag v x)

theorem parent (le : t ≤ u) (x : Y) :
    a.tag t x = a.tag t (a.tag u x) := by
  letI := a.metric
  exact Scale.parent_label (div_le_div_of_nonneg_right
    (tolerance_anti (Nat.cast_le.mpr le)) (by positivity : 0 ≤ (M:ℝ)^n)) x

theorem near (live : 1 ≤ M) {x y : Y} (eq : a.tag t x = a.tag t y)
    (v : unitInterval) : dist ((a.piece x).act v) ((a.piece y).act v) ≤ period t := by
  letI := a.metric
  have pos : 0 < (M:ℝ)^n := pow_pos (Nat.cast_pos.mpr live) n
  have nonneg := div_nonneg (period_pos t).le pos.le
  have le : dist (a.uniform x) (a.uniform y) ≤ period t :=
    (Scale.label_diameter nonneg eq).trans
      ((mul_le_mul_of_nonneg_right (show (Fintype.card Y:ℝ) ≤ (M:ℝ)^n by
        exact_mod_cast a.card) nonneg).trans_eq (mul_div_cancel₀ _ pos.ne'))
  exact (ContinuousMap.dist_le (period_pos t).le).mp le v

theorem apart (live : 1 ≤ M) {x y : Y} (ne : a.tag u x ≠ a.tag u y) :
    ∃ v, 2*period (u+M*n+1) < dist ((a.piece x).act v) ((a.piece y).act v) := by
  letI := a.metric
  have lower : 2*period (u+M*n+1) ≤ period u/(M:ℝ)^n := by
    have h := CutOverlaps.History.Trial.GuardPower.fine (n := n) (p := M) (y := (u:ℝ))
      (show 1 ≤ (M:ℝ) by exact_mod_cast live) (le_refl (M:ℝ))
    rw [CutOverlaps.History.Trial.GuardPower.index,Nat.ceil_natCast] at h
    simpa only [div_eq_inv_mul,period] using h
  by_contra! small
  apply ne
  apply Scale.close_label
  change dist (a.uniform x) (a.uniform y) ≤ _
  exact (ContinuousMap.dist_le ((mul_nonneg (by norm_num : (0:ℝ)≤2)
    (period_pos _).le).trans lower)).mpr (fun v => (small v).trans lower)

end Target

end CutOverlaps.History.Posterior.Analytic
