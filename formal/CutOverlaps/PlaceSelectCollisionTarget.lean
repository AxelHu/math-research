import CutOverlaps.PlaceSelectShieldWitness
import CutOverlaps.HistoryPosteriorAnalyticScale
import DistinctPressure.ComponentEntropy
import CutOverlaps.HistoryGuardPower

/-! The metric of distinct targets is the supremum over the whole
comparison set I. All component labels retain the support as their
codomain. The cardinal bound refers only to the chosen spellings. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ
open CollisionSum
variable {n m d l t u M : ℕ}
omit [Fintype A] [Nonempty A]

structure Target (φ : A → ℂ → ℂ) (I : Set ℂ) (M n : ℕ) (X : Type*) [Fintype X] where
  length : ℕ
  positive : 0 < length
  word : X → List A
  len : ∀ x, (word x).length = length
  compact : IsCompact I
  regular : ∀ x, ContinuousOn (RealMultipliers.word φ (word x)) I
  unique : ∀ x y, EqOn (RealMultipliers.word φ (word x)) (RealMultipliers.word φ (word y)) I → x = y
  card : Fintype.card X ≤ M^n

namespace Target
variable {Y : Type*} [Fintype Y] (a : Target φ I M n Y)

def uniform (x : Y) : C(I,ℂ) :=
  ⟨fun z => run (a.word x) z,(a.regular x).restrict⟩

theorem injective : Function.Injective a.uniform := by
  intro x y eq
  exact a.unique x y fun z hz => ContinuousMap.ext_iff.mp eq ⟨z,hz⟩

abbrev metric : MetricSpace Y :=
  letI : CompactSpace I := isCompact_iff_compactSpace.mp a.compact
  MetricSpace.induced a.uniform a.injective inferInstance

def tag (v : ℕ) (x : Y) : Y :=
  letI : CompactSpace I := isCompact_iff_compactSpace.mp a.compact
  letI := a.metric
  Scale.label (period v / (M:ℝ)^n) x

theorem parent (le : t ≤ u) (x : Y) :
    a.tag t x = a.tag t (a.tag u x) := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp a.compact
  letI := a.metric
  exact Scale.parent_label (div_le_div_of_nonneg_right
    (tolerance_anti (Nat.cast_le.mpr le)) (by positivity : 0 ≤ (M:ℝ)^n)) x

theorem near (live : 1 ≤ M) {x y : Y} (eq : a.tag t x = a.tag t y)
    (v : ℂ) (hv : v ∈ I) : dist (run (a.word x) v) (run (a.word y) v) ≤ period t := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp a.compact
  letI := a.metric
  have pos : 0 < (M:ℝ)^n := pow_pos (Nat.cast_pos.mpr live) n
  have nonneg := div_nonneg (period_pos t).le pos.le
  have le : dist (a.uniform x) (a.uniform y) ≤ period t :=
    (Scale.label_diameter nonneg eq).trans
      ((mul_le_mul_of_nonneg_right (show (Fintype.card Y:ℝ) ≤ (M:ℝ)^n by
        exact_mod_cast a.card) nonneg).trans_eq (mul_div_cancel₀ _ pos.ne'))
  exact (ContinuousMap.dist_le (period_pos t).le).mp le ⟨v,hv⟩

theorem apart (live : 1 ≤ M) {x y : Y} (ne : a.tag u x ≠ a.tag u y) :
    ∃ v ∈ I, 2*period (u+M*n+1) < dist (run (a.word x) v) (run (a.word y) v) := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp a.compact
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
    (period_pos _).le).trans lower)).mpr (fun v => (small v v.property).trans lower)

end Target

end CutOverlaps.History.Sets.Shield
