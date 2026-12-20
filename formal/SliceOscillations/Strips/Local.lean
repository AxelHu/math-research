import SliceOscillations.Strips.Rate

/-! A fixed subset of the plane can be imposed before counting at every level. No topology or measurability is required of it. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Local

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

variable {n : ℕ} {v : Circle} {y : ℝ} {U : Set ℂ} {w : Word n}

def tails (v : Circle) (y : ℝ) (U : Set ℂ) (w : Word n) (k : ℕ) :=
  Finset.univ.filter fun a : Word k => Fin.append w a ∈ hit v y U (n+k)

theorem membership {k : ℕ} {a : Word k} :
    a ∈ tails v y U w k ↔ Fin.append w a ∈ hit v y U (n+k) := by
  simp [tails]

theorem part (v : Circle) (y : ℝ) (U : Set ℂ) (w : Word n) (k : ℕ) :
    tails v y U w k ⊆ hit (v * spin n) (Branches.inverse v w y) univ k :=
  fun _ h => hit_iff.mpr (hit_split (membership.mp h)).2

theorem nonempty (h : w ∈ hit v y U n) (k : ℕ) : (tails v y U w k).Nonempty := by
  obtain ⟨_,m,_,⟨x,rfl⟩,rfl⟩ := mem_hit.mp h
  obtain ⟨z,hz,hx⟩ := prefix_mem (addr k x) x (fun _ => rfl)
  refine ⟨addr k x,membership.mpr (mem_hit.mpr ⟨_,m,z,hz,?_⟩)⟩
  rw [concatenate,hx]

theorem total (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    count v y U (n+k) = ∑ w ∈ hit v y U n, (tails v y U w k).card := by
  classical
  let f (a : Word (n+k)) := if a ∈ hit v y U (n+k) then (1:ℕ) else 0
  have a : count v y U (n+k) = ∑ w, f w := by
    simp [GPBranchCount.count,f]
  have b : (∑ w, f w) = ∑ w : Word n, ∑ d : Word k, f (Fin.append w d) := by
    rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Letter) n k) f,Fintype.sum_prod_type]
    rfl
  have c (w : Word n) : (∑ d : Word k, f (Fin.append w d)) = (tails v y U w k).card := by
    simp [f,tails]
  rw [a,b]
  simp_rw [c]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ u => ?_
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_iff_forall_notMem.mpr fun _ g =>
    u (hit_split (membership.mp g)).1

theorem lower (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    count v y U n ≤ count v y U (n+k) := by
  rw [total]
  have a := Finset.sum_le_sum (s := hit v y U n) (f := fun _ => (1:ℕ))
    (g := fun w => (tails v y U w k).card) (fun _ m => Nat.succ_le_of_lt
      (Finset.card_pos.mpr (nonempty m k)))
  simpa only [Finset.sum_const,smul_eq_mul,mul_one] using a

theorem lift (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) {b : ℝ}
    (cap : ∀ v : Circle, ∀ y : ℝ, (count v y univ k:ℝ) ≤ b) :
    (count v y U (n+k):ℝ) ≤ count v y U n * b := by
  rw [total,Nat.cast_sum]
  have a := Finset.sum_le_sum (s := hit v y U n) (fun w _ =>
    (Nat.cast_le.mpr (Finset.card_le_card (part v y U w k))).trans
      (cap (v * spin n) (Branches.inverse v w y)))
  simpa only [Finset.sum_const,nsmul_eq_mul] using a

theorem upper (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    (count v y U (n+k):ℝ) ≤ count v y U n * (13 / Rate.base * Rate.base^k) :=
  lift v y U n k (fun a b => Rate.total a b k)

end SliceOscillations.Strips.Local
