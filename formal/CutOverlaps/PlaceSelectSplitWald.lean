import CutOverlaps.PlaceSelectSplitMean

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

namespace Sep
variable (p : Sep d a)

theorem step (U : List A) :
    p.avg (fun V => p.mean (U ++ V)) = p.mean U + p.χ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp d.base.core.compact
  have e (V : List A) : p.mean (U ++ V) =
      (∫ x, drift K φ U (act d.base.core V x) ∂p.law) + p.mean V := by
    have h := (drift_continuous d U).comp (act_continuous d.base.core V)
    simp only [mean,drift_append d]
    exact integral_add (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (p.integrable V)
  simp only [Draw.avg,e,mul_add,Finset.sum_add_distrib]
  exact congrArg (· + p.χ) (p.integrate _ (drift_continuous d U)).symm

theorem balanced (U : List A) :
    p.toDraw.BalancedAt (fun V => p.rate * p.mean V) 1 U := by
  rw [Draw.BalancedAt,one_mul]
  have h := congrArg (fun t => p.rate * t) (p.step U)
  simp only [Draw.avg,Finset.mul_sum,mul_add] at h
  have id : p.rate * p.χ = p.info := div_mul_cancel₀ _ (p.χ_pos).ne'
  rw [id] at h
  exact Eq.trans (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _) h

theorem wald (n k : ℕ) :
    (p.restart n k).info = p.rate * (p.restart n k).avg (p.mean) := by
  have h := p.restart_balanced (p.balanced) n k []
  have z : p.mean [] = 0 := by simp [mean,drift_empty]
  simp only [Draw.BalancedAt,List.nil_append,z,mul_zero,zero_add,one_mul] at h
  rw [←h,Draw.avg,Draw.avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem stop_wald (n : ℕ) :
    (p.stop n).info = p.rate * (p.stop n).avg (p.mean) := by
  have h := p.wald n 1
  simpa only [restart,Draw.avg_append,Draw.avg_unit,Draw.info_append,Draw.info_unit,
    add_zero,List.append_nil] using h

theorem stop_interval (pos : 0 ≤ a) (n : ℕ) :
    p.rate * n ≤ (p.stop n).info ∧
      (p.stop n).info ≤ p.rate * (n+p.extra+toll d) := by
  have nn := pos.trans (p.rate_ge pos)
  rw [p.stop_wald]
  refine ⟨mul_le_mul_of_nonneg_left ?_ nn,mul_le_mul_of_nonneg_left ?_ nn⟩
  · calc
      (n:ℝ) = ∑ i, (p.stop n).w i * n := by
        rw [←Finset.sum_mul,Draw.total,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        ((p.cost n i).1.trans (p.bounds _).1) ((p.stop n).positive i).le
  exact (p.stop n).avg_le fun i =>
    (p.bounds _).2.trans (add_le_add_left (p.cost n i).2 _)

end Sep
end Split

end CutOverlaps.History.Sets
