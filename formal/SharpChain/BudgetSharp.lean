import SharpChain.BalancedPath

/-! Closed sharp formula with a point budget, either by itself or
together with a constant width restriction. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
open SharpChain.Separation

variable {d n c N : ℕ} {W : ℕ → ℕ} {B : ℕ → Prop} {s D : ℝ}

/-- Even a weakly larger lower witness identifies the sharp value. -/
theorem exact_from_comparison (hp : 0 < s) (hle : D ≤ s) (he : Estimate W d B D)
    (U : Witness W d c s) (hc : B c) : SharpAt W d B D := by
  obtain ⟨T,_,ht,hu⟩ := he.on_witness U hc
  have h := (pow_le_pow_left₀ hp.le (U.outside T ht) 2).trans hu
  rw [pow_two] at h
  have hs := le_antisymm hle (le_of_mul_le_mul_right h hp)
  subst D
  exact SharpAt.of_witness hp he U hc

/-- A universal constant for the total support problem, with no width input. -/
def TotalEstimate (d n : ℕ) (D : ℝ) : Prop :=
  ∀ (α : Type) [Lattice α] [OrderBot α] [OrderTop α] (r : α → ℕ)
    (S : Finset α) (w : α → ℝ),
    StrictMono r → r ⊤ - r ⊥ = d → (∀ x, 0 ≤ w x) →
    (internalSupport S w).card ≤ n →
    ∃ K ⊆ S, LinearSet K ∧ (∑ x ∈ S \ K, w x)^2 ≤ D * crossMass S S w

theorem TotalEstimate.capped (h : TotalEstimate d n D) (W : ℕ → ℕ) :
    Estimate W d (fun m => m ≤ n) D :=
  fun α _ _ _ r S w hr hd hw _ hn => h α r S w hr hd hw hn

theorem balanced_pos (hd : 2 ≤ d) (hq : 19221 ≤ average d n) :
    0 < Path.sharp d - budgetLoss d n := by
  rw [← budget_value hd hq]
  exact support_pos hq hd n

/-- The extremal lattice can use exactly n positive points and a closest
chain of outside mass equal to its ordered incomparable mass. -/
theorem total_exact (hd : 2 ≤ d) (hq : 19221 ≤ average d n) :
    let D := Path.sharp d - budgetLoss d n
    IsLeast {z | TotalEstimate d n z} D ∧
      ∃ U : Witness (fun _ => average d n + 1) d n D,
        ∃ T ⊆ U.S, LinearSet T ∧ (∑ x ∈ U.S \ T, U.w x) = D := by
  let u := Path.sharp d - budgetLoss d n
  have he : TotalEstimate d n u := by
    unfold u
    intro α _ _ _ r S w hr h hw hn
    subst d
    obtain ⟨T,ht,hT,_,hb⟩ := balanced_support hr hw hd hn hq
    exact ⟨T,ht,hT,hb⟩
  let W := fun _ : ℕ => average d n + 1
  obtain ⟨U⟩ := balanced_witness (W := W) hd hq (fun _ => le_rfl)
  have hp := balanced_pos hd hq
  have h := SharpAt.of_witness hp (he.capped W) U le_rfl
  refine ⟨⟨he,fun z hz => h.2.1.2 (TotalEstimate.capped hz W)⟩,U,?_⟩
  obtain ⟨T,hT,ht,hu⟩ := (he.capped W).on_witness U le_rfl
  refine ⟨T,hT,ht,le_antisymm (le_of_sq_le_sq ?_ hp.le) (U.outside T ht)⟩
  rw [pow_two (Path.sharp d - budgetLoss d n)]
  exact hu

/-- Exact joint formula. A width-limited construction works for N ≤ q.
For N > q the balanced support construction fits the width. -/
theorem uniform_total_exact (hd : 2 ≤ d) (hN : 9600 ≤ N)
    (hq : 19221 ≤ average d n) :
    SharpAt (fun _ => N) d (fun m => m ≤ n)
      (Path.sharp d - max (budgetLoss d n) ((singleCount d:ℝ)/N)) := by
  have he : Estimate (fun _ => N) d (fun m => m ≤ n)
      (Path.sharp d - max (budgetLoss d n) ((singleCount d:ℝ)/N)) := by
    intro α _ _ _ r S w hr h hw hl hn
    subst d
    obtain ⟨T,ht,hT,_,hb⟩ := width_and_support hr hw hd hn hq hN hl
    exact ⟨T,ht,hT,hb⟩
  rcases le_or_gt N (average d n) with h|h
  · have hp := (uniform_exact hd hN).1
    have ha := base_allocation (W := fun _ => N) (k := N) (fun _ => le_rfl) 0 d hd
    rw [Nat.zero_add] at ha
    obtain ⟨U⟩ := ha.realize (by omega) (fun _ _ _ => by omega)
    have hc := base_mono h d
    have hn := (budget_parameters hq).2.2
    exact exact_from_comparison hp (sub_le_sub_left (le_max_right _ _) _) he U (by omega)
  obtain ⟨U⟩ := balanced_witness (W := fun _ => N) hd hq (fun _ => h)
  exact exact_from_comparison (balanced_pos hd hq)
    (sub_le_sub_left (le_max_left _ _) _) he U le_rfl

end SharpChain.Profile
