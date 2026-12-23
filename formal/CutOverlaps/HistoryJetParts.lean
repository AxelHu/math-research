import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! In the chain rule, every term other than the linear outer
term gains two factors of the inner contraction. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}

theorem smaller (c : OrderedFinpartition n) (hc : 1 < c.length)
    (i : Fin c.length) : c.partSize i < n := by
  have total := Fintype.card_congr c.equivSigma
  rw [Fintype.card_sigma,Fintype.card_fin] at total
  simp only [Fintype.card_fin] at total
  have many : Nontrivial (Fin c.length) := Fin.nontrivial_iff_two_le.mpr hc
  obtain ⟨j,hj⟩ := exists_ne i
  have h := Finset.single_le_sum (f := c.partSize) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
  have eq := Finset.add_sum_erase Finset.univ c.partSize (Finset.mem_univ i)
  have pos := c.partSize_pos j
  omega

def factor (n : ℕ) (M : ℝ) := (Fintype.card (OrderedFinpartition n):ℝ) * M^n

theorem factor_nn (n : ℕ) (hM : 1 ≤ M) : 0 ≤ factor n M :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hM) _)

theorem product (c : OrderedFinpartition n) (hc : 1 < c.length)
    (hM : 1 ≤ M) (hv : v ∈ Icc (0:ℝ) 1)
    (small : ∀ j, 0 < j → j < n → |iteratedDeriv j f x| ≤ M*v) :
    |∏ i, iteratedDeriv (c.partSize i) f x| ≤ M^n * v^2 := by
  have nn := zero_le_one.trans hM
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    (fun i _ => small _ (c.partSize_pos i) (smaller c hc i))).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
  exact mul_le_mul (pow_le_pow_right₀ hM c.length_le)
    (pow_le_pow_of_le_one hv.1 hv.2 hc) (pow_nonneg hv.1 _) (pow_nonneg nn _)

end CutOverlaps.History.Jet
