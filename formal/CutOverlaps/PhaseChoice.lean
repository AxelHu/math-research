import CutOverlaps.PhaseSeparation
import CutOverlaps.Cells
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! The total cost of the enlarged strips over the k candidates
is at most the number of coordinates. The full chosen window
therefore works at cost d/k. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Phase

variable {Ω I : Type*} [MeasurableSpace Ω]
    {k : ℕ} {f : Ω → I → ℝ}

def strip (g : Ω → ℝ) (k : ℕ) (θ r : ℝ) := {x | near k (g x) θ r}

def edge (f : Ω → I → ℝ) (k : ℕ) (θ r : ℝ) :=
  ⋃ i, strip (fun x => f x i) k θ r

theorem measurable_strip {g : Ω → ℝ} (hg : Measurable g) (k : ℕ) (θ r : ℝ) :
    MeasurableSet (strip g k θ r) := by
  have e : strip g k θ r = ⋃ z : ℤ, {x | |g x + θ - (z:ℝ)*period k| ≤ r} := by
    ext x
    simp only [strip,near,mem_setOf_eq,mem_iUnion]
  rw [e]
  exact MeasurableSet.iUnion fun _ => measurableSet_le (by fun_prop) measurable_const

theorem measurable_edge [Countable I] (hf : ∀ i, Measurable (fun x => f x i))
    (k : ℕ) (θ r : ℝ) : MeasurableSet (edge f k θ r) :=
  MeasurableSet.iUnion (fun i => measurable_strip (hf i) _ _ _)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem strip_sum {g : Ω → ℝ} (hg : Measurable g) (k : ℕ) (a : ℝ) :
    (∑ i : Fin k, μ.real (strip g k (candidate a i) (3*radius k))) ≤ 1 := by
  have dis : Pairwise (fun i j : Fin k => Disjoint
      (strip g k (candidate a i) (3*radius k)) (strip g k (candidate a j) (3*radius k))) :=
    fun _ _ ne => disjoint_left.mpr fun _ h u => ne (exclusive h u)
  rw [←measureReal_iUnion_fintype dis (fun _ => measurable_strip hg _ _ _)]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

variable [Fintype I]

theorem edge_sum (hf : ∀ i, Measurable (fun x => f x i)) (k : ℕ) (a : ℝ) :
    (∑ i : Fin k, μ.real (edge f k (candidate a i) (3*radius k))) ≤ Fintype.card I := by
  refine (Finset.sum_le_sum (fun i _ => measureReal_iUnion_fintype_le
    (μ := μ) (fun j => strip (fun x => f x j) k (candidate a i) (3*radius k)))).trans ?_
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
    (Finset.sum_le_sum (s := Finset.univ) (fun j _ => strip_sum μ (hf j) k a))

theorem choose (hf : ∀ i, Measurable (fun x => f x i)) (hk : 0 < k) (a : ℝ) :
    ∃ i : Fin k, μ.real (edge f k (candidate a i) (3*radius k)) ≤
      (Fintype.card I:ℝ)/k := by
  by_contra! h
  have ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  have b := Finset.sum_lt_sum_of_nonempty ne (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hk).ne'] at b
  exact b.not_ge (edge_sum μ hf k a)

end CutOverlaps.Phase
