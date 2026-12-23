import CutOverlaps.HistoryScanEstimate

/-! What remains to be read after revealing the initial
address and the suffix. Additional clocks have a fixed price. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable {q : Pack A} [Fintype A] (p : Normal F K D I V i r) {v N : ℕ}
theorem residue {R : Cells (Path q.R)} (known : (CutOverlaps.words q.R l).refines R)
    {e d : ℝ} (cap : pointPrice q p (v+N) ≤ pointPrice q p v + pointPrice q p N + e)
    (tail' : pointPrice q p N ≤
      entropy q.paths univ (q.location p (v+N)) (CutOverlaps.words q.R l) + d) :
    cmi q.paths (CutOverlaps.words q.R l) (q.location p (v+N)) R ≤
      e + d + entropy q.paths univ (q.location p v) R := by
  have h := Shared.signal q.paths (q.location p (v+N)) R (q.location p v)
  have le := entropy_mono q.paths MeasurableSet.univ (q.location p (v+N)) (snd R (q.location p v))
  have exactPrice := refinement_cost q.paths (q.nested p (Nat.le_add_right v N))
  rw [cmi_symm,cmi,Cells.pair_comm R,absorbed known]
  unfold pointPrice at cap tail'
  linarith only [h,le,exactPrice,cap,tail']

theorem clock_cost (l m v : ℕ) (R : Cells (Path q.R)) :
    cmi q.paths (CutOverlaps.words q.R l)
      ((q.location p v).pair (Grid.moved (CutOverlaps.words q.R m) l)) R ≤
        cmi q.paths (CutOverlaps.words q.R l) (q.location p v) R + m * Dictionary.price q.ν id := by
  rw [cmi_chain]
  apply add_le_add le_rfl
  rw [cmi_symm,cmi]
  refine (sub_le_self _ (entropy_nonneg q.paths MeasurableSet.univ _ _)).trans ?_
  rw [←prefix_price (q := q) l]
  apply entropy_mono q.paths MeasurableSet.univ
  intro x
  rw [blank_at]
  exact subset_univ _


end CutOverlaps.History.Sets.Scan
