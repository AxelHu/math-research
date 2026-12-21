import SpreadProjections.Law

/-! Union over deterministic schedules, with chronological conditional estimates. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


variable {ι Ω H : Type*}

def mark (P : Prop) : ℝ := if P then 1 else 0

theorem mark_nonneg (P : Prop) : 0 ≤ mark P := by
  unfold mark
  split <;> norm_num

theorem mark_le_one (P : Prop) : mark P ≤ 1 := by
  unfold mark
  split <;> norm_num

def count (s : Finset ι) (E : ι → Prop) : ℝ := ∑ i ∈ s, mark (E i)

theorem count_card (s : Finset ι) (E : ι → Prop) :
    count s E = ((s.filter E).card : ℝ) := by
  unfold count mark
  exact sum_boole E s

theorem count_le (s : Finset ι) (E : ι → Prop) : count s E ≤ s.card := by
  rw [count_card]
  exact_mod_cast card_filter_le s E

def Nested (ℓ : ℕ → Ω → H) (J : ℕ) : Prop :=
  ∀ (i j : ℕ), i ≤ j → j ≤ J → ∀ x y, ℓ j x = ℓ j y → ℓ i x = ℓ i y

namespace Law

variable [Fintype Ω] (μ : Law Ω)

/-- A threshold need not be integral or positive. In particular the loss of
one terminal step needs no special convention for short paths. -/
theorem schedule_union (s : Finset ι) (E : ι → Ω → Prop) {c : ℝ}
    (hpos : 0 < c) (hle : c ≤ 1) (t : ℝ)
    (hjoint : ∀ u ⊆ s, μ.mass (fun x => ∀ i ∈ u, E i x) ≤ c ^ u.card) :
    μ.mass (fun x => t ≤ count s (fun i => E i x)) ≤ 2 ^ s.card * c ^ t := by
  let F := fun u : Finset ι => fun x => t ≤ (u.card : ℝ) ∧ ∀ i ∈ u, E i x
  calc
    _ ≤ ∑ u ∈ s.powerset, μ.mass (F u) := by
      apply μ.mass_cover
      intro x hx
      rw [count_card] at hx
      exact ⟨s.filter (fun i => E i x), mem_powerset.mpr (filter_subset _ _),
        hx, fun i hi => (mem_filter.mp hi).2⟩
    _ ≤ ∑ _u ∈ s.powerset, c ^ t := by
      refine sum_le_sum fun u hu => ?_
      by_cases h : t ≤ (u.card : ℝ)
      · refine le_trans (μ.mass_mono ?_) ((hjoint u (mem_powerset.mp hu)).trans ?_)
        · exact fun x hx => hx.2
        · rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hpos hle h
      · simpa [F, mass,h] using (Real.rpow_nonneg hpos.le t)
    _ = _ := by simp [card_powerset]

/-- No assumption on conditional probabilities after seeing future labels. -/
theorem multiply_schedule [Fintype H] {J : ℕ} {ℓ : ℕ → Ω → H} (hn : Nested ℓ J)
    (E : ℕ → Ω → Prop) {c : ℝ} (hc : 0 ≤ c)
    (hmeas : ∀ i < J, ∀ x y, ℓ (i+1) x = ℓ (i+1) y → E i x → E i y)
    (hstep : ∀ i < J, ∀ h, μ.mass (fun x => ℓ i x = h ∧ E i x)
      ≤ c * μ.mass (fun x => ℓ i x = h))
    (u : Finset ℕ) (hu : u ⊆ range J) :
    μ.mass (fun x => ∀ i ∈ u, E i x) ≤ c ^ u.card := by
  induction u using Finset.induction_on_max with
  | empty => simp [μ.mass_true]
  | insert i u hi ih =>
    have hiJ := mem_range.mp (hu (mem_insert_self i u))
    have hs : u ⊆ range J := (subset_insert _ _).trans hu
    have hiu : i ∉ u := fun h => (lt_irrefl i) (hi i h)
    let A := fun x => ∀ j ∈ u, E j x
    have hm (x y) (h : ℓ i x = ℓ i y) (ha : A x) : A y :=
      fun j hj => hmeas j (mem_range.mp (hs hj)) x y
        (hn _ _ (hi j hj) hiJ.le x y h) (ha j hj)
    rw [card_insert_of_notMem hiu, pow_succ', μ.mass_congr
      (B := fun x => A x ∧ E i x) (fun x => by simp [A,and_comm])]
    exact (μ.restrict_history (ℓ i) A (E i) c hm (hstep i hiJ)).trans
      (mul_le_mul_of_nonneg_left (ih hs) hc)

theorem chronological [Fintype H] {J : ℕ} {ℓ : ℕ → Ω → H} (hn : Nested ℓ J)
    (E : ℕ → Ω → Prop) {c : ℝ} (hp : 0 < c) (hc : c ≤ 1) (t : ℝ)
    (hmeas : ∀ i < J, ∀ x y, ℓ (i+1) x = ℓ (i+1) y → E i x → E i y)
    (hstep : ∀ i < J, ∀ h, μ.mass (fun x => ℓ i x = h ∧ E i x)
      ≤ c * μ.mass (fun x => ℓ i x = h)) :
    μ.mass (fun x => t ≤ count (range J) (fun i => E i x)) ≤ 2 ^ J * c ^ t := by
  simpa only [card_range] using μ.schedule_union (range J) E hp hc t
    (μ.multiply_schedule hn E hp.le hmeas hstep)

end Law

end SpreadProjections
