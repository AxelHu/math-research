import EntropySlopes.EnergySum
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.Floor

/-!
# Dyadic observations on a finite measure space

At any fixed horizon it suffices to work with the population of fine
labels. The population need not have an interpretation as an i.i.d.
sample. Its weights are the exact masses of the fibres.
-/

open Finset MeasureTheory

noncomputable section

namespace EntropySlopes

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- A bounded measurable vector, with no restriction on the signs of
the coordinates or on atoms in the distribution. -/
structure Observation (Ω : Type*) [MeasurableSpace Ω] (d : ℕ) where
  val : Ω → Fin d → ℝ
  measurable : ∀ i, Measurable fun x => val x i
  bounded : ∃ R : ℝ, ∀ x i, |val x i| ≤ R

namespace Observation

variable (X : Observation Ω d)

theorem measurable_dyad (n : ℕ) : Measurable (dyad X.val n) := by
  apply measurable_pi_lambda
  intro i
  exact ((X.measurable i).const_mul ((2:ℝ)^n)).floor

theorem finite_dyad (n : ℕ) : (Set.range (dyad X.val n)).Finite := by
  obtain ⟨R,hR⟩ := X.bounded
  apply (Set.finite_Icc (fun _ : Fin d => ⌊(2:ℝ)^n * (-R)⌋)
    (fun _ => ⌊(2:ℝ)^n * R⌋)).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨fun i => Int.floor_mono
    (mul_le_mul_of_nonneg_left (abs_le.mp (hR x i)).1 (by positivity)),
    fun i => Int.floor_mono
    (mul_le_mul_of_nonneg_left (abs_le.mp (hR x i)).2 (by positivity))⟩

/-- All labels in the range. Zero-mass labels may be present. -/
def occupied (n : ℕ) := (X.finite_dyad n).toFinset

theorem mem_occupied {n : ℕ} {z : Fin d → ℤ} :
    z ∈ X.occupied n ↔ ∃ x, dyad X.val n x = z :=
  Set.Finite.mem_toFinset _

def code (n : ℕ) (x : Ω) : X.occupied n :=
  ⟨dyad X.val n x,X.mem_occupied.mpr ⟨x,rfl⟩⟩

def corners (n : ℕ) (z : X.occupied n) := signal n z.val

theorem code_measurable (n : ℕ) : Measurable (X.code n) :=
  (X.measurable_dyad n).subtype_mk

theorem coarsen {m n : ℕ} (h : m ≤ n) (x : Ω) :
    dyad (X.corners n) m (X.code n x) = dyad X.val m x :=
  congrFun (signal_coarse X.val h) x

theorem labels_eq {m n : ℕ} (h : m ≤ n) :
    labels (dyad (X.corners n) m) = X.occupied m := by
  ext z
  rw [labels,mem_image,X.mem_occupied]
  constructor
  · rintro ⟨⟨u,hu⟩,_,rfl⟩
    obtain ⟨x,rfl⟩ := X.mem_occupied.mp hu
    exact ⟨x,(X.coarsen h x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨X.code n x,mem_univ _,X.coarsen h x⟩

variable (μ : Measure Ω)

def frequency (n : ℕ) (z : Fin d → ℤ) := μ.real {x | dyad X.val n x = z}

def weights (n : ℕ) (z : X.occupied n) := X.frequency μ n z

theorem weights_nonneg (n : ℕ) (z : X.occupied n) :
    0 ≤ X.weights μ n z := measureReal_nonneg

theorem weights_eq (n : ℕ) (z : X.occupied n) :
    X.weights μ n z = μ.real ((X.code n) ⁻¹' {z}) := by
  unfold weights frequency
  congr 1
  ext x
  change (X.code n x).val = z.val ↔ X.code n x = z
  exact Subtype.ext_iff.symm

variable [IsFiniteMeasure μ]

theorem weight_mass {n : ℕ} (S : Finset (X.occupied n)) :
    mass (X.weights μ n) S = μ.real ((X.code n) ⁻¹' ↑S) := by
  have he : (X.code n) ⁻¹' ↑S = ⋃ z ∈ S, (X.code n) ⁻¹' {z} := by
    ext x
    simp
  rw [he,measureReal_biUnion_finset (Set.pairwiseDisjoint_fiber (X.code n) ↑S)
    (fun z _ => (X.code_measurable n) (measurableSet_singleton z))]
  unfold mass
  exact sum_congr rfl fun z _ => X.weights_eq μ n z

theorem total (n : ℕ) : mass (X.weights μ n) univ = μ.real Set.univ := by
  rw [X.weight_mass μ]
  simp

theorem push_eq {m n : ℕ} (h : m ≤ n) :
    push (X.weights μ n) univ (dyad (X.corners n) m) = X.frequency μ m := by
  funext z
  rw [push,X.weight_mass μ,frequency]
  congr 1
  ext x
  simp [X.coarsen h]

end Observation
end EntropySlopes
