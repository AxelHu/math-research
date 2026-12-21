import MobiusOverlaps.ManyTargets

/-! Prefix failures with an arbitrary prescribed cost.
We reuse the score and the adaptive one-target estimate of MobiusOverlaps.
The shortage estimate here keeps the prefix error as a parameter. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts MobiusOverlaps.Cuts.Process
open scoped Classical
namespace CutOverlaps.Avoid

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [Nonempty A] (p : Process A)
  {a : ℕ} {κ ε : ℝ}

def budgeted (p : Process A) (a : ℕ) (κ ε : ℝ) : Prop := ∀ b : ℕ,
  p.law.real (prefixEvent (b := b) (fun u => ¬ p.good a κ u)) ≤ ε

theorem shortage_cost (h : budgeted p a κ ε) (t : ℕ) :
    (∫ x, p.shortage a κ t x ∂p.law) ≤ t * ε := by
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
    have he : p.law.real E ≤ ε := h (a*t)
    linarith

theorem few_good (h : budgeted p a κ ε) {n : ℕ} (hn : 0 < n) :
    p.law.real {x | p.score a κ (2*n) x < n} ≤ 2*ε := by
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
    nonneg meas bound).trans (shortage_cost p h (2*n))
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (n:ℝ))
  push_cast at e
  linarith

theorem simultaneous_miss {J : Type*} [Fintype J] (h : budgeted p a κ ε)
    (k₀ : 0 < κ) (k₁ : κ < 1) (targets : J → Target A a)
    {n : ℕ} (hn : 0 < n) :
    p.law.real (p.successes κ targets (2*n))ᶜ ≤
      2*ε + (Fintype.card J:ℝ) * (1-κ)^n := by
  let E j := p.exception κ (targets j) n
  let T := {x | p.score a κ (2*n) x < n}
  have small : p.law.real (⋃ j, E j) ≤ (Fintype.card J:ℝ) * (1-κ)^n := by
    refine (measureReal_iUnion_fintype_le E).trans
      ((Finset.sum_le_sum (fun j _ => p.good_but_missed k₀ k₁ (targets j) n)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have cover : (p.successes κ targets (2*n))ᶜ ⊆ T ∪ ⋃ j, E j := by
    intro x hx
    by_cases t : x ∈ T
    · exact Or.inl t
    change ¬ ∀ j, ∃ i < 2*n, p.hit κ (targets j) i x at hx
    push Not at hx
    obtain ⟨j,hj⟩ := hx
    exact Or.inr (mem_iUnion.mpr ⟨j,le_of_not_gt t,hj⟩)
  exact (measureReal_mono cover).trans
    ((measureReal_union_le _ _).trans (add_le_add (few_good p h hn) small))

end CutOverlaps.Avoid
