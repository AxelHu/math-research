import SliceOscillations.Visits.Targets

/-! One block length suffices for every finite family of admissible
observations and all their independent clock offsets. The entry times
can depend on the observations. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.CommonGap

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Targets LocalControl Distribution

variable {d : ℕ}

def Joint (B : ℕ) (ε : ℝ) (v : Fin d → Circle) (y : Fin d → ℝ) : Prop :=
  ∃ N : ℕ, ∀ s : Fin d → ℕ, (∀ j, N ≤ s j) → ∀ x u : Circle, ∃ k ≤ B,
    dist (x * spin k) u < ε ∧ ∀ j, |CountLaw.sample (v j) (y j) (s j+k)| < ε

theorem all (d : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ B : ℕ, ∀ (v : Fin d → Circle) (y : Fin d → ℝ), (∀ j, Admissible (v j) (y j)) →
      Joint B ε v y := by
  choose k U r o m b using fun t : Parameters d => hit t.1 t.2.1 t.2.2 p
  let A := fun t => window ε (U t) (k t)
  have cover : (univ : Set (Parameters d)) ⊆ ⋃ t, A t :=
    fun t _ => mem_iUnion.mpr ⟨t,r t,mem_iInter.mpr (m t)⟩
  obtain ⟨F,z⟩ := isCompact_univ.elim_finite_subcover A
    (fun t => opened (o t) (k t) ε) cover
  refine ⟨F.sup k,fun v y a => ?_⟩
  have later : ∀ᶠ n in atTop, ∀ t ∈ F, ∀ j ∈ (Finset.univ : Finset (Fin d)),
      v j * spin n ∈ U t j → |CountLaw.sample (v j) (y j) n| < ε :=
    (eventually_all_finset F).mpr fun t _ =>
      (eventually_all_finset _).mpr fun j _ => b t j (a j)
  obtain ⟨N,h⟩ := eventually_atTop.mp later
  refine ⟨N,fun s u x w => ?_⟩
  let q : Parameters d := (x,w,fun j => v j * spin (s j))
  obtain ⟨t,f,g,l⟩ := mem_iUnion₂.mp (z (mem_univ q))
  refine ⟨k t,Finset.le_sup f,g,fun j => ?_⟩
  apply h (s j+k t) (Nat.le_trans (u j) (Nat.le_add_right _ _)) t f j (Finset.mem_univ j)
  rw [spin,pow_add,← mul_assoc]
  exact mem_iInter.mp l j

def Single (d B : ℕ) (ε : ℝ) (v : Circle) (a : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ s ≥ N, ∀ (l : Fin d → ℕ) (u : Circle), ∃ k ≤ B,
    dist (v * spin (s+k)) u < ε ∧ ∀ j, |a (s+k+l j)| < ε

theorem one (d : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ B : ℕ, ∀ {v : Circle} {y : ℝ}, Admissible v y →
      Single d B ε v (CountLaw.sample v y) := by
  obtain ⟨B,h⟩ := all d p
  refine ⟨B,fun {v y} a => ?_⟩
  obtain ⟨N,m⟩ := h (fun _ => v) (fun _ => y) (fun _ => a)
  refine ⟨N,fun s t l u => ?_⟩
  obtain ⟨k,z,r,b⟩ := m (fun j => s+l j)
    (fun _ => t.trans (Nat.le_add_right _ _)) (v * spin s) u
  refine ⟨k,z,?_,fun j => ?_⟩
  · rw [spin,pow_add,← mul_assoc]
    exact r
  rw [Nat.add_right_comm]
  exact b j

end SliceOscillations.Visits.CommonGap
