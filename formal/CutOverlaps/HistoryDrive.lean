import CutOverlaps.HistoryTiming

/-! A return test over a uniform filling. The labels, their reference law
and the filtration are constructed from the resampled coordinates.
Only equations between consecutive analytic states have to be supplied. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

open AnalyticOverlaps.Field
variable {A : Type*} {U : Type} {k ℓ m : ℕ} {Ω O : Set ℂ}
  {φ : A → ℂ → ℂ} {c : Coding A U ℓ} {t : Timing k ℓ m} {η B T δ : ℝ}

structure Prescribed (A : Type*) (t : Timing k ℓ m) where
  left : ℕ → List A
  right : ℕ → List A
  left_length : ∀ i ≤ k, (left i).length = t.duration (2*i)
  right_length : ∀ i ≤ k, (right i).length = t.duration (2*i)

structure Run (Ω O : Set ℂ) (φ : A → ℂ → ℂ) (c : Coding A U ℓ) (t : Timing k ℓ m)
    (p : Prescribed A t) (η B T δ : ℝ) (w : Rows U k) (R : ℕ → ℂ → ℂ) : Prop where
  initial : ∀ z ∈ closure Ω, R 0 z = z
  state : ∀ j ≤ 2*k+1, State O (R j) δ
  fixed : ∀ i ≤ k, ∀ z ∈ closure Ω,
    R (2*i) (AnalyticOverlaps.Field.word φ (p.left i) z) = AnalyticOverlaps.Field.word φ (p.right i) (R (2*i+1) z)
  marked : ∀ i : Fin k, ∀ z ∈ closure Ω,
    R (2*i.val+1) (c.map φ (w i) z) = c.map φ (w i) (R (2*i.val+1+1) z)
  motion : ∀ i : Fin k, ∃ z ∈ closure Ω,
    tolerance (η*(B^(t.start i.val)*T)) < ‖R (2*i.val+1+1) z - z‖
  terminal : ∀ z ∈ closure Ω, ‖R (2*k+1) z - z‖ ≤ tolerance (2*(B^m*T))

variable [Fintype U] [DecidableEq U] [Nonempty U] {p : Prescribed A t}
  {B₀ T₀ rate : ℝ}

def past (a : U) (n : ℕ) : Rows U k → Rows U k := visible a (n/2)

omit [Fintype U] [DecidableEq U] [Nonempty U] in
theorem past_even (a : U) (i : ℕ) : past (k := k) a (2*i) = visible a i := by
  rw [past,show 2*i/2 = i by omega]

omit [Fintype U] [DecidableEq U] [Nonempty U] in
theorem past_odd (a : U) (i : ℕ) : past (k := k) a (2*i+1) = visible a i := by
  rw [past,show (2*i+1)/2 = i by omega]

omit [Fintype U] [DecidableEq U] [Nonempty U] in
theorem past_end (a : U) (i : ℕ) : past (k := k) a (2*i+1+1) = visible a (i+1) := by
  rw [past,show (2*i+1+1)/2 = i+1 by omega]

omit [Nonempty U] in
theorem trial (a : U) (hℓ : 0 < ℓ) {E : Rows U k → Prop} {R : Rows U k → ℕ → ℂ → ℂ}
    (h : ∀ w, E w → Run Ω O φ c t p η B T δ w (R w)) :
    Trial Ω O φ c (Fintype.card U : ℝ)⁻¹ δ (threshold η B T t.atStep)
      equal E (2*k+1) (marks k) (past a) (fun j w => R w j) t.duration := by
  refine ⟨⟨fun _ => a, fun w => visible_zero a w⟩,
    ⟨id, fun w hw => (h w hw).initial⟩, fun j hj w hw => (h w hw).state j hj,
    marks_sub k, fun j hj => Nat.sub_pos_of_lt (t.increase hℓ _ hj), ?_⟩
  intro j hj
  obtain ⟨i,rfl|rfl⟩ := parity j
  · rw [past_even,past_odd]
    have hi : i ≤ k := by omega
    exact Change.fixed (even_out i k) (p.left i) (p.right i) (p.left_length i hi)
      (p.right_length i hi) (fun w hw => (h w hw).fixed i hi)
  · rw [past_odd,past_end]
    let u : Fin k := ⟨i,by omega⟩
    refine Change.marked (reveal a u) (fun _ => le_rfl) (t.odd_duration i).symm
      (fun w hw => (h w hw).marked u) ?_
    intro w hw
    rw [threshold, Timing.odd_step]
    exact (h w hw).motion u

theorem count (est : Estimate Ω O φ c (Fintype.card U : ℝ)⁻¹ B₀ T₀ δ η rate)
    (hℓ : 0 < ℓ) (hB : B₀ ≤ B) (hT : T₀ ≤ T) (D : Finset (Rows U k))
    (h : ∀ w ∈ D, ∃ R, Run Ω O φ c t p η B T δ w R) :
    (D.card : ℝ) / (Fintype.card U : ℝ)^k ≤ (2:ℝ)^(-rate*k) := by
  classical
  choose! R hR using h
  let a := Classical.arbitrary U
  have result := est (Rows U k) equal (· ∈ D) _ _ _ _ _ _ B T hB hT equal_nonneg
    equal_total (t.clock hℓ) (trial a hℓ hR) (fun w hw => by
      rw [Timing.terminal]
      exact (hR w hw).terminal)
  rw [marks_card,probability] at result
  have eq : ∀ h : DecidablePred (fun w => w ∈ D),
      @Finset.filter _ (fun w => w ∈ D) h Finset.univ = D := by intro h; ext; simp
  rw [eq] at result
  simpa only [equal, Finset.sum_const, nsmul_eq_mul, Rows, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, div_eq_mul_inv, neg_mul] using result

end CutOverlaps.History
