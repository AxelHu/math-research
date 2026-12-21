import BarrierPhase.InfinitePath
import BarrierPhase.Asymptotic

/-!
# The infinite-tree theorem for a linear absorbing barrier

A ray stays alive exactly when every slot it uses exists and every
partial sum of its physical displacements is at most n times the
slope. The sample points are labelings of all finite words.
-/

namespace BarrierPhase.Family

open MeasureTheory Set Filter Topology Real

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (F : Family Ω ι)

def word (a : ℕ → ι) : ℕ → List ι
  | 0 => []
  | n+1 => word a n ++ [a n]

def alive (δ : ℝ) : Set (Tree Ω ι) :=
  {t | ∃ a : ℕ → ι, ∀ n : ℕ, F.a (t (word a n)) (a n) = 1 ∧
    (∑ j ∈ Finset.range n, F.d (t (word a j)) (a j)) ≤ n*δ}

theorem path_address (δ : ℝ) (t : Tree Ω ι) (a : ℕ → ι) (n : ℕ) (w : List ι) :
    (F.path δ t 0 a n).1 w = t (word a n ++ w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    change (F.path δ t 0 a n).1 (a n :: w) = _
    rw [ih,word,List.append_assoc]
    rfl

theorem path_height (δ : ℝ) (t : Tree Ω ι) (a : ℕ → ι) (n : ℕ) :
    (F.path δ t 0 a n).2 =
      (∑ j ∈ Finset.range n, F.d (t (word a j)) (a j)) - n*δ := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path,state]
    dsimp only
    rw [ih,F.path_address,List.append_nil,Finset.sum_range_succ,Nat.cast_succ]
    ring

theorem alive_eq (δ : ℝ) : F.alive δ = F.rays δ 0 := by
  ext t
  simp only [alive,rays,mem_setOf_eq,F.path_height,F.path_address,
    List.append_nil,sub_nonpos,and_comm]

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem alive_measurable (δ : ℝ) : MeasurableSet (F.alive δ) := by
  rw [F.alive_eq,F.rays_eq]
  exact MeasurableSet.iInter (fun n ↦ F.reach_measurable δ n 0)

theorem actual_survival (δ : ℝ) :
    (F.P.tree ι).real (F.alive δ) = F.survival δ 0 := by
  have h := tendsto_measure_iInter_atTop (μ := F.P.tree ι)
    (fun n ↦ (F.reach_measurable δ n 0).nullMeasurableSet)
    (F.reach_antitone δ 0) ⟨0,measure_ne_top _ _⟩
  have hr := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  rw [F.alive_eq,F.rays_eq]
  apply tendsto_nhds_unique _ (F.val_tendsto δ 0)
  change Tendsto (fun n ↦ (F.P.tree ι).real (F.reach δ n 0)) atTop _ at hr
  simpa only [F.reach_prob] using hr

theorem linear_barrier :
    ∃ k K η : ℝ, 0 < k ∧ 0 < K ∧ 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      k*exp (-√(F.step.C/δ)) ≤ (F.P.tree ι).real (F.alive δ) ∧
      (F.P.tree ι).real (F.alive δ) ≤ K*exp (-√(F.step.C/δ)) := by
  simp only [F.actual_survival]
  exact F.two_sided

theorem linear_log_error :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      0 < (F.P.tree ι).real (F.alive δ) ∧
      |log ((F.P.tree ι).real (F.alive δ)) + √(F.step.C/δ)| ≤ A := by
  simp only [F.actual_survival]
  exact F.bounded_error

end

end BarrierPhase.Family
