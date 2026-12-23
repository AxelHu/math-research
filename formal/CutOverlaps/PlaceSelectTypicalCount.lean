import CutOverlaps.HistoryVarWindows
import CutOverlaps.HistoryVarSchedule

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
namespace Typical
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Law A) (erg : Ergodic (shift 1) p.μ)

def heads (a : A) : Set (Path A) := {w | w 0 = a}

def freq (a : A) := p.μ.real (heads a)

def visit (a : A) := (heads a).indicator (fun _ => (1:ℝ))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem truncate (x : Path A) (h : m ≤ n) :
    (List.ofFn (block 0 n x)).take m = List.ofFn (block 0 m x) := by
  apply List.ext_getElem
  · simp [h]
  intro i hi hj
  simp [block]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem count (a : A) (x : Path A) (n : ℕ) :
    ((List.ofFn (block 0 n x)).count a:ℝ) = Drift.total (shift 1) (visit a) n x := by
  rw [Drift.path_total]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ',show (fun i : Fin n => block 0 (n+1) x i.castSucc) = block 0 n x
      from rfl,List.concat_eq_append,List.count_append,Nat.cast_add,ih,
      Finset.sum_range_succ]
    simp [List.count_singleton,block,visit,heads,Set.indicator,shift]

include erg in
omit [Fintype A] in
theorem point (a : A) {ε : ℝ} (pos : 0 < ε) :
    ∀ᵐ x ∂p.μ, ∀ᶠ j : ℕ in atTop,
      |((List.ofFn (block 0 j x)).count a:ℝ) - freq p a * j| ≤ ε*j := by
  have hm : MeasurableSet (heads a) :=
    (show Measurable (fun x : Path A => x 0) from measurable_pi_apply 0)
      (measurableSet_singleton a)
  have me : Measurable (visit a) := measurable_const.indicator hm
  have it : Integrable (visit a) p.μ := (integrable_const _).indicator hm
  have hi (x) : visit a x ≤ 1 := by simp [visit,Set.indicator]; split <;> norm_num
  have lo (x) : 0 ≤ visit a x := by simp [visit,Set.indicator]; split <;> norm_num
  have eq : ∫ x, visit a x ∂p.μ = freq p a := integral_indicator_one hm
  have L := Drift.point_lower erg me it hi (show freq p a-ε < ∫ x, visit a x ∂p.μ by linarith)
  have H := Drift.point_upper erg me it lo (show ∫ x, visit a x ∂p.μ < freq p a+ε by linarith)
  filter_upwards [L,H] with x l h
  filter_upwards [l,h] with j u v
  rw [count,abs_le]
  constructor <;> linarith

end Typical
end Variation

end CutOverlaps.History.Sets
