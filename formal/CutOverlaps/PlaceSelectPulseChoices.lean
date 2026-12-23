import CutOverlaps.PlaceSelectPulseStop

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers
variable {B : Type*} [NeZero n] {V : Submodule ℝ ℂ} {q : Frame A}
namespace Pulse
variable (W : B → Word A n)

variable {F : RealMultipliers.OpenFamily Ω q.map} [Fintype A] [Nonempty A]
local notation "run" => RealMultipliers.word q.map

theorem choices (c : Core F K) : ∃ B C : ℕ, ∀ m : ℕ, 1 ≤ m → ∀ z ∈ K, ∃ w : List A,
    1 ≤ w.length ∧ w.length ≤ B*m ∧ period (m+C) ≤ ‖Guard.lin q w‖ ∧
    ∀ y ∈ K, dist (run w y) z ≤ period m := by
  obtain ⟨i,_,low⟩ := Finset.univ.exists_min_image q.radius Finset.univ_nonempty
  obtain ⟨j,_,high⟩ := Finset.univ.exists_max_image q.radius Finset.univ_nonempty
  obtain ⟨D,hd⟩ := (Ball.periods_zero.eventually (ge_mem_nhds (q.positive i))).exists
  obtain ⟨g,hg⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/2 by norm_num) (q.contract j)
  obtain ⟨b,hb⟩ := ((Ball.periods_zero.mul_const (diam K)).eventually
    (ge_mem_nhds (show (0:ℝ) * diam K < 1 by simp))).exists
  refine ⟨g*(1+b),b+D,fun m hm z hz => ?_⟩
  obtain ⟨w,hw,sw,lw,uw,a,ha,e⟩ := shrink c hz D (m+b) g (by omega) (q.radius j)
    (q.positive j).le hg.le (fun r => hd.trans (low r (Finset.mem_univ _)))
    (fun r => high r (Finset.mem_univ _))
  rw [add_assoc] at lw
  refine ⟨w,hw,?_,lw,fun y hy => ?_⟩
  · rw [mul_assoc]
    apply sw.trans
    exact Nat.mul_le_mul_left _ (by
      rw [add_mul,one_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hm) _)
  rw [←e,apply_dist]
  refine (mul_le_mul uw (dist_le_diam_of_mem c.compact.isBounded hy ha)
    dist_nonneg (period_pos _).le).trans ?_
  rw [Angles.period_add,mul_assoc]
  exact mul_le_of_le_one_right (period_pos _).le hb

end Pulse
end Variation

end CutOverlaps.History.Sets
