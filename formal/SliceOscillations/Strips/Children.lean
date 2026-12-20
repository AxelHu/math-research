import SliceOscillations.Paths

/-! Each hitting word has a hitting child. Any uniform bound on the first
level at the rotated direction controls the number of hitting children of every
parent, regardless of projected overlaps. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Strips.Children

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

set_option maxRecDepth 4096

variable {n : ℕ} {v : Circle} {y : ℝ} {w : Word n}

def children (v : Circle) (y : ℝ) (w : Word n) :=
  Finset.univ.filter fun d : Word 1 => Fin.append w d ∈ hit v y univ (n+1)

theorem membership {d : Word 1} :
    d ∈ children v y w ↔ Fin.append w d ∈ hit v y univ (n+1) := by
  simp [children]

theorem nonempty (h : w ∈ hit v y univ n) : (children v y w).Nonempty := by
  obtain ⟨_,⟨z,m,rfl⟩,rfl⟩ := hit_iff.mp h
  rw [tiny.self_similar] at m
  obtain ⟨a,z,b,rfl⟩ := mem_iUnion.mp m
  refine ⟨fun _ => a,membership.mpr (hit_iff.mpr ⟨_,⟨z,b,rfl⟩,?_⟩)⟩
  rw [Branches.concatenate]
  rfl

theorem part (v : Circle) (y : ℝ) (w : Word n) :
    children v y w ⊆ hit (v * spin n) (Branches.inverse v w y) univ 1 :=
  fun _ h => hit_iff.mpr (hit_split (membership.mp h)).2

theorem total (v : Circle) (y : ℝ) (n : ℕ) :
    count v y univ (n+1) = ∑ w ∈ hit v y univ n, (children v y w).card := by
  classical
  let f (a : Word (n+1)) := if a ∈ hit v y univ (n+1) then (1:ℕ) else 0
  have a : count v y univ (n+1) = ∑ w, f w := by
    simp [GPBranchCount.count,f]
  have b : (∑ w, f w) = ∑ w : Word n, ∑ d : Word 1, f (Fin.append w d) := by
    rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Letter) n 1) f,Fintype.sum_prod_type]
    rfl
  have c (w : Word n) : (∑ d : Word 1, f (Fin.append w d)) = (children v y w).card := by
    simp [f,children]
  rw [a,b]
  simp_rw [c]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ u => ?_
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_iff_forall_notMem.mpr fun _ g =>
    u (hit_split (membership.mp g)).1

theorem monotone (v : Circle) (y : ℝ) (n : ℕ) :
    count v y univ n ≤ count v y univ (n+1) := by
  rw [total]
  have u := Finset.sum_le_sum (s := hit v y univ n) (f := fun _ => (1:ℕ))
    (g := fun w => (children v y w).card) (fun _ m => Nat.succ_le_of_lt
      (Finset.card_pos.mpr (nonempty m)))
  simpa only [Finset.sum_const,smul_eq_mul,mul_one] using u

def Cap (v : Circle) (k : ℕ) : Prop := ∀ y, count v y univ 1 ≤ k

theorem lift {k : ℕ} (h : Cap (v * spin n) k) (y : ℝ) :
    count v y univ (n+1) ≤ count v y univ n * k := by
  rw [total]
  have u := Finset.sum_le_sum (s := hit v y univ n) (fun w _ =>
    (Finset.card_le_card (part v y w)).trans (h _))
  simpa only [Finset.sum_const,smul_eq_mul] using u

end SliceOscillations.Strips.Children
