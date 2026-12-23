import CutOverlaps.PlaceSelectPulseProduct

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

variable {F : RealMultipliers.OpenFamily Ω q.map} {x : ℂ}
local notation "run" => RealMultipliers.word q.map

theorem unit (N : ℕ) : period N ≤ 1 := by
  rw [period,tolerance_nat]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem stop (c : Core F K) (hx : x ∈ K) (D N : ℕ) (r : ℝ)
    (low : ∀ i, period D ≤ ‖q.a i‖) (high : ∀ i, ‖q.a i‖ ≤ r)
    (m : ℕ) :
    ∃ w : List A, w.length ≤ m ∧ period (N+D) ≤ ‖Guard.lin q w‖ ∧
      (‖Guard.lin q w‖ ≤ period N ∨ ‖Guard.lin q w‖ ≤ r^m) ∧
      ∃ y ∈ K, run w y = x := by
  induction m with
  | zero =>
    exact ⟨[],le_rfl,by rw [Guard.lin_nil,norm_one]; exact unit _,Or.inr
      (by rw [Guard.lin_nil,norm_one,pow_zero]),x,hx,rfl⟩
  | succ m ih =>
    obtain ⟨w,sw,lh,sh,y,hy,eq⟩ := ih
    by_cases endp : ‖Guard.lin q w‖ ≤ period N
    · exact ⟨w,by omega,lh,Or.inl endp,y,hy,eq⟩
    obtain ⟨i,z,hz,e⟩ := c.back y hy
    have step : ‖Guard.lin q (w++[i])‖ = ‖Guard.lin q w‖*‖q.a i‖ := by
      rw [Guard.lin_append,Guard.lin_cons,Guard.lin_nil,mul_one,norm_mul]
    refine ⟨w++[i],by simp [sw],?_,Or.inr ?_,z,hz,?_⟩
    · rw [step,Angles.period_add]
      exact mul_le_mul (le_of_not_ge endp) (low i) (period_pos _).le (norm_nonneg _)
    · have u := sh.resolve_left endp
      rw [step,pow_succ]
      exact mul_le_mul u (high i) (norm_nonneg _) ((norm_nonneg _).trans u)
    rw [RealMultipliers.word_append]
    change run w (q.map i z) = x
    rw [e,eq]

theorem shrink (c : Core F K) (hx : x ∈ K) (D N g : ℕ) (hn : 1 ≤ N)
    (r : ℝ) (hr : 0 ≤ r) (pg : r^g ≤ 1/2)
    (low : ∀ i, period D ≤ ‖q.a i‖) (high : ∀ i, ‖q.a i‖ ≤ r) :
    ∃ w : List A, 1 ≤ w.length ∧ w.length ≤ g*N ∧ period (N+D) ≤ ‖Guard.lin q w‖ ∧
      ‖Guard.lin q w‖ ≤ period N ∧ ∃ y ∈ K, run w y = x := by
  obtain ⟨w,sw,lh,sh,e⟩ := stop c hx D N r low high (g*N)
  have mid : r^(g*N) ≤ period N := by
    rw [period,tolerance_nat,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hr _) pg _
  have small := sh.elim id (fun h => h.trans mid)
  refine ⟨w,?_,sw,lh,small,e⟩
  by_contra! h
  have nil : w = [] := List.length_eq_zero_iff.mp (by omega)
  rw [nil,Guard.lin_nil,norm_one,period,tolerance_nat] at small
  exact small.not_gt (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))

end Pulse
end Variation

end CutOverlaps.History.Sets
