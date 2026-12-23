import CutOverlaps.HistoryTailLower
import CutOverlaps.HeavyFibre
import CutOverlaps.PacketGainListTail
import CutOverlaps.PacketGainGrid

/-! Natural dyadic cells on the genuine closed interval, including the singleton at 1.
Build the retained children separately over each possible coarse label. -/

noncomputable section
open Set MeasureTheory Filter Topology DistinctPressure.PacketGain
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Angles Components Phase

variable {ν : Measure unitInterval} [IsProbabilityMeasure ν]
    {a b c t β : ℝ} {u v N : ℕ}

abbrev bins (v : ℕ) := grid unitInterval v

theorem bins_eq (v : ℕ) (z w : unitInterval) :
    w ∈ (bins v).atPoint z ↔ digit v 0 w.val = digit v 0 z.val := by
  change digit v 0 (max 0 (min 1 w.val)) = digit v 0 (max 0 (min 1 z.val)) ↔ _
  simp only [min_eq_right w.property.2,min_eq_right z.property.2,
    max_eq_right w.property.1,max_eq_right z.property.1]

theorem bins_nested (le : u ≤ v) : (bins v).refines (bins u) := by
  intro x y h
  exact (bins_eq _ _ _).mpr (nested le ((bins_eq _ _ _).mp h))

def binCode (v : ℕ) (U : Set unitInterval) :=
  if h : U.Nonempty then digit v 0 h.choose.val else 0

theorem binCode_eq (v : ℕ) (z : unitInterval) :
    binCode v ((bins v).atPoint z) = digit v 0 z.val := by
  have h : ((bins v).atPoint z).Nonempty := ⟨z,(bins v).mem z⟩
  rw [binCode,dif_pos h]
  exact (bins_eq v _ _).mp h.choose_spec

def fibre (u : ℕ) (k : ℤ) := {z : unitInterval | digit u 0 z.val = k}

theorem fibre_meas (u : ℕ) (k : ℤ) : MeasurableSet (fibre u k) :=
  ((measurable_subtype_coe.add_const (0:ℝ)).div_const (period u)).floor
    (measurableSet_singleton k)

def lists (large : ∀ u, 1-β/2 ≤ ν.real (heavy ν (bins (u+N)) (bins u) t)) :
    Probe.ShortTails ν (fun z => z.val) N ⌊(2:ℝ)^t⌋₊ β where
  set u := heavy ν (bins (u+N)) (bins u) t
  meas u := heavy_measurable _ _ _ _
  mass := large
  keep u k := (children ν (bins (u+N)) t (fibre u k)).image (binCode (u+N))
  size u k := by
    refine Finset.card_image_le.trans (Nat.le_floor ?_)
    have h := child_count ν (bins (u+N)) t (fibre u k) (fibre_meas u k)
    rw [tolerance,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),←div_eq_mul_inv,
      div_le_one (by positivity)] at h
    exact h
  selected u z h := by
    have e : fibre u (digit u 0 z.val) = (bins u).atPoint z :=
      Set.ext fun w => (bins_eq u z w).symm
    exact Finset.mem_image.mpr ⟨(bins (u+N)).atPoint z, e.symm ▸ heavy_child h,
      binCode_eq _ _⟩

theorem short (low : ∀ u, Lower ν (bins (u+N)) (bins u) a b)
    (high : ∀ u, entropy ν univ (bins (u+N)) (bins u) ≤ c)
    (gap : a < t) (room : c+b-a ≤ β/2*(t-a)) :
    Nonempty (Probe.ShortTails ν (fun z => z.val) N ⌊(2:ℝ)^t⌋₊ β) :=
  ⟨lists (fun u => (low u).large (high u) gap room)⟩

end CutOverlaps.History.Tail
