import CutOverlaps.PlaceSelectSplitGrid

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {U W H : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

open Angles
variable {ν : Measure K} [IsProbabilityMeasure ν] {u v N : ℕ} {β c : ℝ}

def binCode (v : ℕ) (U : Set K) :=
  if h : U.Nonempty then Lens.square v h.choose.val else (0,0)

theorem binCode_eq (compact : IsCompact K) (v : ℕ) (z : K) :
    binCode v ((bins K v).atPoint z) = Lens.square v z.val := by
  have h : ((bins K v).atPoint z).Nonempty := ⟨z,(bins K v).mem z⟩
  rw [binCode,dif_pos h]
  exact (bins_eq compact v _ _).mp h.choose_spec

def fibre (K : Set ℂ) (u : ℕ) (k : ℤ × ℤ) := {z : K | Lens.square u z.val = k}

theorem fibre_meas (K : Set ℂ) (u : ℕ) (k : ℤ × ℤ) : MeasurableSet (fibre K u k) :=
  ((((Complex.continuous_re.measurable.comp measurable_subtype_coe).add_const (0:ℝ)).div_const
    (period u)).floor.prodMk
      (((Complex.continuous_im.measurable.comp measurable_subtype_coe).add_const (0:ℝ)).div_const
        (period u)).floor) (measurableSet_singleton k)

def lists (compact : IsCompact K) (large : ∀ u, 1-β/2 ≤ ν.real (heavy ν (bins K (u+N)) (bins K u) t)) :
    Lens.Tails ν (fun z => z.val) N ⌊(2:ℝ)^t⌋₊ β where
  set u := heavy ν (bins K (u+N)) (bins K u) t
  meas u := heavy_measurable _ _ _ _
  mass := large
  keep u k := (children ν (bins K (u+N)) t (fibre K u k)).image (binCode (u+N))
  size u k := by
    refine Finset.card_image_le.trans (Nat.le_floor ?_)
    have h := child_count ν (bins K (u+N)) t (fibre K u k) (fibre_meas K u k)
    rw [tolerance,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),←div_eq_mul_inv,
      div_le_one (by positivity)] at h
    exact h
  selected u z h := by
    have e : fibre K u (Lens.square u z.val) = (bins K u).atPoint z :=
      Set.ext fun w => (bins_eq compact u z w).symm
    exact Finset.mem_image.mpr ⟨(bins K (u+N)).atPoint z, e.symm ▸ heavy_child h,
      binCode_eq compact _ _⟩

theorem short (compact : IsCompact K) (low : ∀ u, Tail.Lower ν (bins K (u+N)) (bins K u) a b)
    (high : ∀ u, entropy ν univ (bins K (u+N)) (bins K u) ≤ c)
    (gap : a < t) (room : c+b-a ≤ β/2*(t-a)) :
    Nonempty (Lens.Tails ν (fun z => z.val) N ⌊(2:ℝ)^t⌋₊ β) :=
  ⟨lists compact (fun u => (low u).large (high u) gap room)⟩

end Split

end CutOverlaps.History.Sets
