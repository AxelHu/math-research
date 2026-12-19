import Mathlib.Analysis.SpecificLimits.Basic
import JointCap.Block

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {η T q v ρ : ℝ}

/-! The positive operator on measures uses the moment coefficients as
weights. It does not require addresses, disintegration or separation. -/

structure Scheme (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V)
    (η T q v ρ : ℝ) where
  block : (P : K) → Block μ K X P.val η T q v ρ

namespace Scheme

variable (D : Scheme μ K X η T q v ρ)

def child (P : K) (i : (D.block P).family.I) : K :=
  ⟨P.val.comp ((D.block P).family.U i), (D.block P).valid.stable i _ P.property⟩

def transfer (N : K → Measure V) (P : K) : Measure V :=
  ∑ i, ENNReal.ofReal ((D.block P).factor i) •
    (N (D.child P i)).map ((D.block P).family.atPoint i)

def layer : ℕ → K → Measure V
  | 0, _ => μ
  | n + 1, P => D.transfer (layer n) P

def potential (P : K) : Measure V :=
  Measure.sum (fun n => D.layer n P)

theorem dominated (P : K) : μ ≤ D.potential P :=
  Measure.le_sum (fun n => D.layer n P) 0

variable [BorelSpace V]

theorem transfer_apply (N : K → Measure V) (P : K) {s : Set V}
    (hs : MeasurableSet s) :
    D.transfer N P s = ∑ i, ENNReal.ofReal ((D.block P).factor i) *
      N (D.child P i) ((D.block P).family.atPoint i ⁻¹' s) := by
  simp only [transfer, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply ((D.block P).family.measurable_atPoint _) hs]

theorem transfer_le (P : K) (N : K → Measure V) {C : ℝ≥0∞}
    (h : ∀ Q, N Q Set.univ ≤ C) :
    D.transfer N P Set.univ ≤ ENNReal.ofReal ρ * C := by
  rw [D.transfer_apply N P MeasurableSet.univ]
  simp only [Set.preimage_univ]
  calc
    _ ≤ ∑ i, ENNReal.ofReal ((D.block P).factor i) * C :=
      Finset.sum_le_sum fun i _ => mul_le_mul_right (h (D.child P i)) _
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
        (fun i _ => ((D.block P).factor_pos i).le)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (D.block P).sum_factor) _

theorem layer_le [IsProbabilityMeasure μ] (n : ℕ) (P : K) :
    D.layer n P Set.univ ≤ ENNReal.ofReal ρ ^ n := by
  induction n generalizing P with
  | zero => simp [layer]
  | succ n ih =>
    rw [pow_succ']
    exact D.transfer_le P _ ih

theorem potential_mass [IsProbabilityMeasure μ] (P : K) :
    D.potential P Set.univ ≤ (1 - ENNReal.ofReal ρ)⁻¹ := by
  rw [potential, Measure.sum_apply _ MeasurableSet.univ, ← ENNReal.tsum_geometric]
  exact ENNReal.tsum_le_tsum fun n => D.layer_le n P

theorem finite_potential [IsProbabilityMeasure μ] (hρ : ρ < 1) (P : K) :
    IsFiniteMeasure (D.potential P) :=
  ⟨lt_of_le_of_lt (D.potential_mass P)
    (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hρ)))⟩

theorem recurrence (P : K) :
    D.potential P = μ + D.transfer D.potential P := by
  ext s hs
  rw [Measure.add_apply, D.transfer_apply _ _ hs, potential,
    Measure.sum_apply _ hs, tsum_eq_zero_add' ENNReal.summable]
  simp only [layer, D.transfer_apply _ _ hs, potential, Measure.sum_apply_of_countable]
  congr 1
  simp_rw [← ENNReal.tsum_mul_left]
  have comm := ENNReal.tsum_comm (f := fun (n : ℕ) (i : (D.block P).family.I) =>
    ENNReal.ofReal ((D.block P).factor i) *
      D.layer n (D.child P i) ((D.block P).family.atPoint i ⁻¹' s))
  simpa only [tsum_fintype] using comm

theorem transfer_dominated (P : K) :
    D.transfer D.potential P ≤ D.potential P := by
  exact (Measure.le_add_left le_rfl).trans_eq (D.recurrence P).symm

end Scheme

end JointCap
