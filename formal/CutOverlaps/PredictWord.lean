import CutOverlaps.Predict

/-!
# Predictable comparison for words

Each history contains the entire visible context and all preceding reveals.
The comparison can vary with the index. The accumulated logarithmic cost
is charged only on the event being estimated.
-/

noncomputable section
open Set MeasureTheory Finset
namespace CutOverlaps

variable {Ω α : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ → MeasurableSpace Ω}
    {X : ℕ → Ω → α} {F : ℕ → Ω → ℝ}

structure Record (m : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → α)
    (F : ℕ → Ω → ℝ) (m₀ : MeasurableSpace Ω) : Prop where
  inc : Monotone m
  full : ∀ i, m i ≤ m₀
  next : ∀ i a, MeasurableSet[m (i+1)] {x | X i x = a}
  seen : ∀ i, Measurable[m i] (F i)
  nn : ∀ i x, 0 ≤ F i x

def word (X : ℕ → Ω → α) {n : ℕ} (y : Fin n → α) :=
  {x | ∀ i : Fin n, X i x = y i}

lemma word_succ (X : ℕ → Ω → α) {n : ℕ} (y : Fin (n+1) → α) :
    word X y = word X (fun i : Fin n => y i.castSucc) ∩ {x | X n x = y (Fin.last n)} := by
  ext x
  exact Fin.forall_fin_succ' (P := fun i : Fin (n+1) => X i x = y i)

namespace Record

lemma past (h : Record m X F m₀) {n : ℕ} (y : Fin n → α) :
    MeasurableSet[m n] (word X y) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word_succ]
    exact (show MeasurableSet[m (n+1)] _ from
      h.inc (Nat.le_succ n) _ (ih _)).inter (h.next n _)

lemma cost (h : Record m X F m₀) (n : ℕ) :
    Measurable[m n] (fun x => ∑ i ∈ range n, F i x) :=
  (range n).measurable_fun_sum fun i hi =>
    (h.seen i).mono (h.inc (mem_range.mp hi).le) le_rfl

theorem discounted (h : Record m X F m₀) {D : Set Ω}
    (hd : MeasurableSet[m 0] D) {p : ℕ → α → ℝ} (hn : ∀ i a, 0 ≤ p i a)
    {n : ℕ} (hp : ∀ i, i < n → ∀ a, ∀ᵐ x ∂μ, x ∈ D →
      μ[({z | X i z = a} : Set Ω).indicator (fun _ => (1:ℝ)) | m i] x ≤
        Real.exp (F i x) * p i a) (y : Fin n → α) :
    (∫ x in D ∩ word X y, Real.exp (-(∑ i ∈ range n, F i x)) ∂μ) ≤
      μ.real D * ∏ i : Fin n, p i (y i) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    let u : Fin n → α := fun i => y i.castSucc
    let a := y (Fin.last n)
    have md : MeasurableSet[m n] D := h.inc (Nat.zero_le n) _ hd
    have mb : MeasurableSet[m₀] {x | X n x = a} := h.full _ _ (h.next n a)
    have hs : ∀ x, 0 ≤ ∑ i ∈ range n, F i x := fun x => sum_nonneg fun i _ => h.nn i x
    simp only [word_succ, ← Set.inter_assoc, sum_range_succ, Fin.prod_univ_castSucc]
    refine (step_integral (h.full n) (md.inter (h.past u)) mb
      (h.cost n) (h.seen n) hs (h.nn n) (q := p n a) ?_).trans ?_
    · filter_upwards [hp n (Nat.lt_succ_self n) a] with x hx
      exact fun d => hx d.1
    · refine (mul_le_mul_of_nonneg_left (ih (fun i hi => hp i (Nat.lt_succ_of_lt hi)) u) (hn n a)).trans_eq ?_
      change p n a * (μ.real D * ∏ i : Fin n, p i (u i)) = μ.real D * ((∏ i : Fin n, p i (u i)) * p n a)
      ring

end Record
end CutOverlaps
