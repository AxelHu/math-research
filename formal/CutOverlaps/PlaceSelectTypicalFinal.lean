import CutOverlaps.PlaceSelectTypicalUniform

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

def tol (i : ℕ) := 1/((i:ℝ)+1)

theorem positive (i : ℕ) : 0 < tol i := by unfold tol; positivity

theorem tends : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

include erg in
theorem choose (i : ℕ) : ∃ n : ℕ, i+1 ≤ n ∧ (family p (tol i) n).Nonempty ∧
    (p.window n).real {w | List.ofFn w ∉ family p (tol i) n} < tol i := by
  obtain ⟨n,hn,small⟩ := ((eventually_ge_atTop (i+1)).and
    ((rare p erg (positive i)).eventually_lt_const (positive i))).exists
  refine ⟨n,hn,?_,small⟩
  by_contra none
  have eq : {w : Word A n | List.ofFn w ∉ family p (tol i) n} = univ :=
    eq_univ_of_forall fun _ => fun h => none ⟨_,h⟩
  have bound : tol i ≤ 1 := (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  change (p.window n).real {w | List.ofFn w ∉ family p (tol i) n} < _ at small
  rw [eq,probReal_univ] at small
  exact small.not_ge bound

end Typical

open Typical

theorem typical [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Law A) (erg : Ergodic (shift 1) p.μ) :
    ∃ r : Schedule A, (∀ i, 0 < r.n i) ∧ (∀ i, (r.W i).Nonempty) ∧
      Tendsto (fun i => (p.window (r.n i)).real {w | List.ofFn w ∉ r.W i}) atTop (𝓝 0) := by
  choose n hn live bad using Typical.choose p erg
  let r : Schedule A := {
    n := n
    go := tendsto_atTop_mono (f := id) (fun i => (Nat.le_succ i).trans (hn i)) tendsto_id
    p := freq p
    positive := fun _ => measureReal_nonneg
    W := fun i => Typical.family p (tol i) (n i)
    len := fun _ _ hw => hw.1
    uniform := by
      intro ε pos
      filter_upwards [tends.eventually (ge_mem_nhds pos)] with i hi
      intro w hw j hj a
      exact (hw.2 j hj a).trans (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)) }
  exact ⟨r,fun i => lt_of_lt_of_le (Nat.succ_pos i) (hn i),live,
    squeeze_zero (fun _ => measureReal_nonneg) (fun i => (bad i).le) tends⟩

end Variation

end CutOverlaps.History.Sets
