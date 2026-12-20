import MobiusOverlaps.Shortage
import MobiusOverlaps.Supermartingale

/-! Simultaneous adaptive hits. The common event with too few
good prefixes costs at most one quarter, independently of how
many target functions are being tested. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace MobiusOverlaps.Cuts

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [Nonempty A]

theorem Depends.event {b : ℕ} {f : Path A → Prop} (h : Depends b f) :
    MeasurableSet {x | f x} := by
  have e : {x | f x} = prefixEvent (b := b) (fun u => f (extend u)) := by
    ext x
    exact Iff.of_eq (h.value (u := block 0 b x) (x := x) rfl)
  rw [e]
  exact prefix_measurable _

namespace Process

variable (p : Process A) {a : ℕ} {κ : ℝ}

def exception (κ : ℝ) (f : Target A a) (n : ℕ) :=
  {x | n ≤ p.score a κ (2*n) x ∧ p.missed κ f (2*n) x}

theorem good_but_missed (k₀ : 0 < κ) (k₁ : κ < 1) (f : Target A a) (n : ℕ) :
    p.law.real (p.exception κ f n) ≤ (1-κ)^n := by
  have hk := sub_pos.mpr k₁
  have meas : MeasurableSet (p.exception κ f n) :=
    (measurableSet_le measurable_const (p.score_depends κ a (2*n)).measurable).inter
      (p.missed_depends κ f (2*n)).event
  have score (x) (h : x ∈ p.exception κ f n) :
      ((1-κ)⁻¹)^n ≤ p.capital κ f (2*n) x := by
    rw [capital,if_pos h.2]
    exact pow_le_pow_right₀ ((one_le_inv₀ hk).mpr (by linarith)) h.1
  have e := (below_integral ((p.capital_depends κ f (2*n)).integrable p.law)
    (p.capital_nonneg κ f k₁ _) meas score).trans (p.unconditioned f k₁ _)
  rwa [inv_pow,←div_eq_mul_inv,div_le_iff₀ (pow_pos hk n),one_mul] at e

variable {J : Type*} [Fintype J]

def successes (κ : ℝ) (targets : J → Target A a) (t : ℕ) :=
  {x | ∀ j, ∃ i < t, p.hit κ (targets j) i x}

theorem success_mass (h : p.budgeted a κ) (k₀ : 0 < κ) (k₁ : κ < 1)
    (targets : J → Target A a) {n : ℕ} (hn : 0 < n)
    (size : (Fintype.card J:ℝ) * (1-κ)^n ≤ 1/4) :
    1/2 ≤ p.law.real (p.successes κ targets (2*n)) := by
  let E j := p.exception κ (targets j) n
  let T := {x | p.score a κ (2*n) x < n}
  let G := p.successes κ targets (2*n)
  have small : p.law.real (⋃ j, E j) ≤ 1/4 := by
    refine (measureReal_iUnion_fintype_le E).trans
      ((Finset.sum_le_sum (fun j _ => p.good_but_missed k₀ k₁ (targets j) n)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact size
  have cover : (univ : Set (Path A)) ⊆ G ∪ (T ∪ ⋃ j, E j) := by
    intro x _
    by_cases t : x ∈ T
    · exact Or.inr (Or.inl t)
    by_cases g : x ∈ G
    · exact Or.inl g
    change ¬ ∀ j, ∃ i < 2*n, p.hit κ (targets j) i x at g
    push Not at g
    obtain ⟨j,hj⟩ := g
    exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j,le_of_not_gt t,hj⟩))
  have e := (measureReal_mono (μ := p.law) cover).trans (measureReal_union_le _ _)
  rw [probReal_univ] at e
  have b : p.law.real T ≤ 1/4 := p.few_good h hn
  change 1/2 ≤ p.law.real G
  linarith only [e,b,small,measureReal_union_le (μ := p.law) T (⋃ j, E j)]

end Process
end MobiusOverlaps.Cuts
