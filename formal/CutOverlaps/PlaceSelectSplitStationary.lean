import CutOverlaps.PlaceSelectSplitImage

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

theorem pack_fixed (q : Pack A) (base : Normal F K D I V i r) :
    image base.core q.ν q.word (q.seedLaw base) = q.seedLaw base := by
  have h := q.seed_joint base
  have eq : (evaluate base.core q.word) ∘ (fun w : Path q.R => (w 0,q.seed base (shift 1 w))) =
      q.seed base := by
    funext w
    apply Subtype.ext
    change q.map φ (w 0) (q.point φ (shift 1 w)) = q.point φ w
    have goal := q.split base 1 w
    rw [q.row_path] at goal
    simpa [composeMaps] using goal
  unfold image
  rw [← h.map_eq,Measure.map_map (eval_meas _ _) h.measurable,eq]
  rfl

namespace Sep
variable (p : Sep d a)

theorem positive_length (i : p.X) : 0 < (p.word i).length := by
  by_contra! h
  have up := p.steep i
  rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h),empty d] at up
  exact zero_lt_one.not_ge up

def pack : Pack A where
  R := p.X
  ν := p.ν
  word := p.word
  positive := p.positive_length

def law := p.pack.seedLaw d.base

instance probability : IsProbabilityMeasure p.law := p.pack.seed_probability d.base

theorem initial : stationary d.base.core p.law p.avg := by
  intro S mS
  have eq : image d.base.core p.ν p.word p.law = p.law := pack_fixed p.pack d.base
  have h := image_real d.base.core p.ν p.word p.law mS
  rw [eq] at h
  simpa only [expect,p.weight,Draw.avg] using h

theorem restart_fixed (n k : ℕ) : stationary d.base.core p.law (p.restart n k).avg := by
  intro S mS
  let g := fun U : List A => p.law.real (act d.base.core U ⁻¹' S)
  have h (U : List A) : p.toDraw.BalancedAt g 0 U := by
    rw [Draw.BalancedAt,zero_mul,add_zero]
    simp only [g,act_append,preimage_comp]
    exact (p.initial _ ((act_continuous _ U).measurable mS)).symm
  have id := p.restart_balanced h n k []
  simp only [Draw.BalancedAt,List.nil_append,zero_mul,add_zero] at id
  exact id.symm

theorem stop_fixed (n : ℕ) : stationary d.base.core p.law (p.stop n).avg := by
  intro S mS
  have h := p.restart_fixed n 1 S mS
  simpa only [restart,Draw.avg_append,Draw.avg_unit,List.append_nil] using h

end Sep
end Split

end CutOverlaps.History.Sets
