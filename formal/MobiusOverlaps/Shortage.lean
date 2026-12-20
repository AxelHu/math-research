import MobiusOverlaps.Trials

/-! The failed-prefix budget is shared by all targets, so its
probability cost is incurred just once. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace MobiusOverlaps.Cuts

theorem below_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    {S : Set X} (hs : MeasurableSet S) {c : ℝ} (hc : ∀ x ∈ S, c ≤ f x) :
    μ.real S * c ≤ ∫ x, f x ∂μ := by
  have h : S.indicator (fun _ => c) ≤ f := by
    intro x
    by_cases e : x ∈ S
    · rw [indicator_of_mem e]
      exact hc x e
    · rw [indicator_of_notMem e]
      exact hf₀ x
  have a := integral_mono ((integrable_const c).indicator hs) hf h
  rwa [integral_indicator hs,setIntegral_const,smul_eq_mul] at a

namespace Process

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [Nonempty A] (p : Process A)
  {a : ℕ} {κ : ℝ}

def budgeted (a : ℕ) (κ : ℝ) := ∀ b : ℕ,
  p.law.real (prefixEvent (b := b) (fun u => ¬ p.good a κ u)) ≤ 1/8

theorem shortage_cost (h : p.budgeted a κ) (t : ℕ) :
    (∫ x, p.shortage a κ t x ∂p.law) ≤ t / 8 := by
  induction t with
  | zero =>
    simp [shortage,score]
  | succ t ih =>
    let E := prefixEvent (b := a*t) (fun u => ¬ p.good a κ u)
    have hm : MeasurableSet E := prefix_measurable _
    have e : p.shortage a κ (t+1) =
        fun x => p.shortage a κ t x + E.indicator (fun _ => (1:ℝ)) x := by
      funext x
      have hx : x ∈ E ↔ ¬ p.available a κ t x := Iff.rfl
      by_cases g : p.available a κ t x
      · rw [indicator_of_notMem (mt hx.mp (not_not.mpr g)),shortage,shortage,score,if_pos g]
        push_cast
        ring
      · rw [indicator_of_mem (hx.mpr g),shortage,shortage,score,if_neg g]
        push_cast
        ring
    rw [e,integral_add ((p.shortage_depends κ a t).integrable p.law)
      ((integrable_const _).indicator hm),integral_indicator hm,setIntegral_const,
      smul_eq_mul,mul_one,Nat.cast_succ]
    have he : p.law.real E ≤ 1/8 := h (a*t)
    linarith

theorem few_good (h : p.budgeted a κ) {n : ℕ} (hn : 0 < n) :
    p.law.real {x | p.score a κ (2*n) x < n} ≤ 1/4 := by
  have meas : MeasurableSet {x | p.score a κ (2*n) x < n} :=
    measurableSet_lt (p.score_depends κ a (2*n)).measurable measurable_const
  have nonneg (x : Path A) : 0 ≤ p.shortage a κ (2*n) x :=
    sub_nonneg.mpr (by exact_mod_cast p.score_le κ a (2*n) x)
  have bound (x : Path A) (hx : x ∈ {x | p.score a κ (2*n) x < n}) :
      (n:ℝ) ≤ p.shortage a κ (2*n) x := by
    unfold shortage
    rw [le_sub_iff_add_le]
    exact_mod_cast (show n + p.score a κ (2*n) x ≤ 2*n from
      by change p.score a κ (2*n) x < n at hx; omega)
  have e := (below_integral ((p.shortage_depends κ a (2*n)).integrable p.law)
    nonneg meas bound).trans (p.shortage_cost h (2*n))
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (n:ℝ))
  push_cast at e
  linarith

end Process
end MobiusOverlaps.Cuts
