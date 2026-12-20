import SharpChain.BudgetSharp

/-! Without a width restriction, the universal coefficient is approached
by explicit finite lattices. For positive incomparable mass the coefficient
cannot be attained on finite support except at rank three. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
open SharpChain.Separation

def Unrestricted (d : ℕ) (D : ℝ) : Prop :=
  ∀ (α : Type) [Lattice α] [OrderBot α] [OrderTop α] (r : α → ℕ)
    (S : Finset α) (w : α → ℝ),
    StrictMono r → r ⊤ - r ⊥ = d → (∀ x, 0 ≤ w x) →
    ∃ K ⊆ S, LinearSet K ∧ (∑ x ∈ S \ K, w x)^2 ≤ D * crossMass S S w

variable {d : ℕ}

/-- A quantitative finite-support deficit with no budget assumption. -/
theorem finite_deficit {α : Type*} [Lattice α] [OrderBot α] [OrderTop α]
    {r : α → ℕ} (hr : StrictMono r) (hd : 2 ≤ r ⊤ - r ⊥)
    (S : Finset α) {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∃ K ⊆ S, LinearSet K ∧
      (∀ T ⊆ S, LinearSet T → ∑ x ∈ S \ K, w x ≤ ∑ x ∈ S \ T, w x) ∧
      (∑ x ∈ S \ K, w x)^2 ≤
        (Path.sharp (r ⊤-r ⊥) - (singleCount (r ⊤-r ⊥):ℝ)/↑(max 9600 S.card)) *
          crossMass S S w := by
  apply uniform_width hr hd hw (le_max_left _ _)
  intro i _ _
  refine le_trans (Finset.card_le_card ?_) (le_max_right _ _)
  exact fun x hx => (mem_level.mp (Finset.mem_filter.mp hx).1).1

theorem finite_strict {α : Type*} [Lattice α] [OrderBot α] [OrderTop α]
    {r : α → ℕ} (hr : StrictMono r) (hd : 2 ≤ r ⊤ - r ⊥)
    (hne : r ⊤-r ⊥ ≠ 3) (S : Finset α) {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hp : 0 < crossMass S S w) :
    ∃ K ⊆ S, LinearSet K ∧
      (∀ T ⊆ S, LinearSet T → ∑ x ∈ S \ K, w x ≤ ∑ x ∈ S \ T, w x) ∧
      (∑ x ∈ S \ K, w x)^2 < Path.sharp (r ⊤-r ⊥) * crossMass S S w := by
  obtain ⟨K,hk,hc,hm,hb⟩ := finite_deficit hr hd S hw
  have ha : 0 < singleCount (r ⊤-r ⊥) := by unfold singleCount; omega
  have hn : 0 < max 9600 S.card := by omega
  exact ⟨K,hk,hc,hm,hb.trans_lt (mul_lt_mul_of_pos_right (sub_lt_self _ (by positivity)) hp)⟩

/-- A finite example violating any proposed smaller unrestricted bound. -/
theorem approach_sharp (hd : 2 ≤ d) {z : ℝ} (hz : z < Path.sharp d) :
    ∃ n D, z < D ∧ SharpAt (fun _ => n) d (fun _ => True) D := by
  have hp : 0 < Path.sharp d-z := sub_pos.mpr hz
  obtain ⟨m,hm⟩ := exists_nat_gt ((singleCount d:ℝ)/(Path.sharp d-z))
  let n := max 9600 m
  have hn : 9600 ≤ n := le_max_left _ _
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := (div_lt_iff₀ hp).mp (hm.trans_le (Nat.cast_le.mpr (show m ≤ n from le_max_right _ _)))
  have hc : (singleCount d:ℝ)/n < Path.sharp d-z := (div_lt_iff₀ hn').mpr (by rwa [mul_comm])
  exact ⟨n,_,by linarith only [hc],uniform_exact hd hn⟩

theorem unrestricted_exact (hd : 2 ≤ d) :
    IsLeast {D | Unrestricted d D} (Path.sharp d) := by
  constructor
  · intro α _ _ _ r S w hr he hw
    subst d
    obtain ⟨K,hk,hc,_,hb⟩ := finite_deficit hr hd S hw
    have hp := crossMass_nonneg (S := S) (T := S) (fun x _ => hw x) (fun x _ => hw x)
    exact ⟨K,hk,hc,hb.trans (mul_le_mul_of_nonneg_right
      (sub_le_self _ (by positivity)) hp)⟩
  intro z hz
  by_contra! h
  obtain ⟨n,D,hl,hs⟩ := approach_sharp hd h
  have he : Estimate (fun _ => n) d (fun _ => True) z :=
    fun α _ _ _ r S w hr he hw _ _ => hz α r S w hr he hw
  exact hl.not_ge (hs.2.1.2 he)

/-- At rank three the order-four plane gives exact attainment. -/
theorem rank_three_attained :
    SharpAt (fun _ => 9600) 3 (fun _ => True) (Path.sharp 3) := by
  simpa only [show singleCount 3 = 0 by decide, Nat.cast_zero, zero_div, sub_zero] using
    (uniform_exact (by decide : 2 ≤ 3) (le_refl 9600))

end SharpChain.Profile
