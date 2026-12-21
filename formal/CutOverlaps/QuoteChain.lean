import CutOverlaps.QuoteRow

/-! Exponential moments for a sequence of forecasts. A negative
log-likelihood is counted in bits. An almost everywhere bound is
enough so that no choices on null cells affect the conclusion. -/

noncomputable section
open MeasureTheory
namespace CutOverlaps

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : ℝ}
    {f g : Ω → ℝ}

def Moment (μ : Measure Ω) (f : Ω → ℝ) (M : ℝ) : Prop :=
  ∃ h : Ω → ℝ, Integrable h μ ∧ (∫ x, h x ∂μ) ≤ M ∧
    ∀ᵐ x ∂μ, Real.exp (f x * Real.log 2) ≤ h x

theorem Moment.mono (h : Moment μ f M) (le : ∀ᵐ x ∂μ, g x ≤ f x) :
    Moment μ g M := by
  obtain ⟨u,it,cost,major⟩ := h
  refine ⟨u,it,cost,?_⟩
  filter_upwards [major,le] with x hx hle
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle log_two_pos.le)).trans hx

namespace Cells
open Set

variable [IsProbabilityMeasure μ] {X Y : ℕ → Cells Ω} {F : ℕ → Ω → ℝ} {n : ℕ}

def profit (μ : Measure Ω) (X Y : ℕ → Cells Ω) (F : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) :=
  ∑ i ∈ Finset.range n, (score μ univ (X i) (Y i) x - F i x)

def wealth (μ : Measure Ω) (X Y : ℕ → Cells Ω) (F : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) :=
  Real.exp (profit μ X Y F n x * Real.log 2)

theorem wealth_succ (μ : Measure Ω) (X Y : ℕ → Cells Ω) (F : ℕ → Ω → ℝ)
    (n : ℕ) (x : Ω) :
    wealth μ X Y F (n+1) x = wealth μ X Y F n x * payoff μ (X n) (Y n) (F n) x := by
  simp only [wealth,profit,payoff,Finset.sum_range_succ,add_mul,Real.exp_add]

theorem quote_bound (nn : 0 ≤ M)
    (quote : ∀ i < n, Quote μ (X i) (Y i) M (F i))
    (next : ∀ i < n, (Y (i+1)).refines ((Y i).pair (X i))) :
    (Y n).Known (wealth μ X Y F n) ∧ (∫ x, wealth μ X Y F n x ∂μ) ≤ M^n := by
  induction n with
  | zero =>
    rw [show wealth μ X Y F 0 = fun _ => 1 by funext x; simp [wealth,profit]]
    exact ⟨Known.const _ _,by simp⟩
  | succ n ih =>
    obtain ⟨seen,cost⟩ := ih (fun i hi => quote i (by omega)) (fun i hi => next i (by omega))
    have q := quote n (by omega)
    have eq : wealth μ X Y F (n+1) =
        fun x => wealth μ X Y F n x * payoff μ (X n) (Y n) (F n) x :=
      funext (wealth_succ _ _ _ _ _)
    rw [eq,pow_succ]
    exact ⟨((seen.mono ((Y n).fst (X n))).mul q.known).mono (next n (by omega)),
      (q.weighted seen (fun _ => (Real.exp_pos _).le)).trans (mul_le_mul_of_nonneg_right cost nn)⟩

theorem quote_moment (nn : 0 ≤ M)
    (quote : ∀ i < n, Quote μ (X i) (Y i) M (F i))
    (next : ∀ i < n, (Y (i+1)).refines ((Y i).pair (X i))) :
    Moment μ (profit μ X Y F n) (M^n) := by
  obtain ⟨seen,cost⟩ := quote_bound nn quote next
  exact ⟨_,seen.integrable μ,cost,ae_of_all _ (fun _ => le_rfl)⟩

end Cells
end CutOverlaps
