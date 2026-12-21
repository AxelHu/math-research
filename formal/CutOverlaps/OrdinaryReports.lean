import CutOverlaps.FirstSchedule

/-! Ordinary exponential reports may depend on the entire
sample. The extra linear exponent makes the canonical component
label of the spelling a function of the report. No independence
or consistency between the given reports is required. -/

noncomputable section
open Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components
open Phase Grid

variable {A M : Type*} [MeasurableSpace A] [Monoid M] [MetricSpace M]
    {f : A → M} {p : Process A} {S : ℝ}

def OrdinaryReports (f : A → M) (p : Process A) (S : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∃ P : Cells (Path A),
      Accurate f n P (period (L*n)) ∧ entropyOf p P ≤ (S+err n) * (n:ℝ)

variable [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

def ordinary (f : A → M) (B n : ℕ) := report f n (period (B*n+1))

theorem ordinary_accurate (f : A → M) (B n : ℕ) :
    Accurate f n (ordinary f B n) (period (B*n+1)) :=
  fun _ _ h => report_close (period_pos _).le h

theorem ordinary_spelled (f : A → M) (B n : ℕ) :
    (words A n).refines (ordinary f B n) :=
  fun x y h => resolves f n (period_pos _).le x
    ((product_eq f n x y).mpr (multiply_depends f n h))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem linear_gap {B n L : ℕ} (hn : 1 ≤ n)
    (hL : (B:ℝ) + 1 + symbolBits (Fintype.card A) ≤ L) :
    period (L*n) ≤ cutoff A n (period (B*n+1)) := by
  apply proposal_gap le_rfl
  push_cast
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [one,mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) n)]

theorem OrdinaryReports.canonical (r : OrdinaryReports f p S) (B : ℕ) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, entropyOf p (ordinary f B n) ≤ (S+err n) * (n:ℝ) := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((B:ℝ) + 1 + symbolBits (Fintype.card A))
  obtain ⟨err,lim,all⟩ := r (L+1) (Nat.succ_pos _)
  refine ⟨err,lim,?_⟩
  filter_upwards [all,eventually_ge_atTop 1] with n h hn
  obtain ⟨P,acc,bound⟩ := h
  refine (entropy_refinement p (R := P) ?_).trans bound
  intro x y same
  exact report_link ((acc y x same).trans
    (linear_gap hn (hL.le.trans (Nat.cast_le.mpr (Nat.le_succ _)))))

end CutOverlaps.Components
