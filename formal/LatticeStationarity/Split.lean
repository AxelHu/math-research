import LatticeStationarity.Words

/-! Turn the two-sided arithmetic obstruction into separation of
an actual list of blocks with arbitrary unused gaps. -/

noncomputable section

namespace LatticeStationarity

open Finset

variable {K : Type*} [Field K] {β : K} {S : Finset K} {g : ℕ}

def join (a : List K) (g : ℕ) (b : List K) : List K :=
  a ++ (List.replicate g 0 ++ b)

theorem join_value (β : K) (a : List K) (g : ℕ) (b : List K) :
    value β (join a g b) = value β a + β ^ a.length * (β ^ g * value β b) := by
  rw [join, append_value, append_value, zero_value, List.length_replicate, zero_add]

theorem to_cancellation (hn : β ≠ 0) {a b : List K} (ha : Allowed S a)
    (hb : Allowed S b) (he : value β (join a g b) = 0) :
    Cancellation S β a.length (g+1) (value β⁻¹ a.reverse) := by
  rw [join_value] at he
  obtain ⟨f,hf,ef⟩ := ha.reverse.digit_expansion β⁻¹
  rw [List.length_reverse] at hf ef
  obtain ⟨u,hu,eu⟩ := hb.digit_expansion β
  refine ⟨⟨f,hf,ef⟩, b.length,u,hu,?_⟩
  rw [← eu]
  apply mul_left_cancel₀ (pow_ne_zero a.length hn)
  rw [mul_neg, ← reverse_value hn, ← mul_neg]
  have hx : -value β a = β ^ a.length * (β ^ g * value β b) := neg_eq_of_add_eq_zero_right he
  rw [hx,pow_succ]
  ring

theorem split (hn : β ≠ 0) {a b : List K} (ha : Allowed S a)
    (hb : Allowed S b) (he : value β (join a g b) = 0)
    (sep : ∀ z, Cancellation S β a.length (g+1) z → z = 0) :
    value β a = 0 ∧ value β b = 0 := by
  have h := sep _ (to_cancellation hn ha hb he)
  have hl : value β a = 0 := by
    apply mul_left_cancel₀ hn
    rw [reverse_value hn, h, mul_zero, mul_zero]
  rw [join_value, hl, zero_add] at he
  exact ⟨hl,(mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn))).resolve_left
    (pow_ne_zero _ hn)⟩

abbrev Block (K : Type*) := List K × ℕ

/-- The second component is the number of zeros following the block. -/
def concatenate : List (Block K) → List K
  | [] => []
  | (a,g) :: t => join a g (concatenate t)

theorem allowed_concat [DecidableEq K] (l : List (Block K))
    (ha : ∀ p ∈ l, Allowed S p.1) : Allowed (insert 0 S) (concatenate l) := by
  induction l with
  | nil => simp [Allowed,concatenate]
  | cons p l ih =>
    obtain ⟨a,g⟩ := p
    intro x hx
    rw [concatenate, join, List.mem_append, List.mem_append] at hx
    rcases hx with hx|hx|hx
    · exact mem_insert_of_mem (ha (a,g) (by simp) x hx)
    · exact mem_insert.mpr (Or.inl (List.mem_replicate.mp hx).2)
    · exact ih (fun p hp => ha _ (List.mem_cons_of_mem _ hp)) x hx

theorem GapProperty.blocks {cost : ℝ → ℕ → ℝ} (h : GapProperty β cost) (hn : β ≠ 0)
    (S : Finset K) :
    ∃ A : ℝ, 0 < A ∧ ∀ l : List (Block K),
      (∀ p ∈ l, Allowed S p.1) →
      (∀ p ∈ l.dropLast, cost A p.1.length < (p.2 : ℝ)) →
      value β (concatenate l) = 0 → ∀ p ∈ l, value β p.1 = 0 := by
  classical
  obtain ⟨A,hA,hsep⟩ := h (insert 0 S)
  refine ⟨A,hA,?_⟩
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨a,g⟩ := p
    intro hL hG he
    by_cases hnil : l = []
    · subst l
      simp [concatenate, join_value, value] at he
      simpa using he
    rw [List.dropLast_cons_of_ne_nil hnil] at hG
    have ha := hL (a,g) (by simp)
    have hg := hG (a,g) (by simp)
    have ht (q) (hq : q ∈ l) := hL q (List.mem_cons_of_mem _ hq)
    have hgT (q) (hq : q ∈ l.dropLast) := hG q (List.mem_cons_of_mem _ hq)
    have hl := allowed_concat l ht
    have hu : Allowed (insert 0 S) a := fun x hx => mem_insert_of_mem (ha x hx)
    have hg' : cost A a.length < ((g+1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact lt_of_lt_of_le hg (le_add_of_nonneg_right zero_le_one)
    obtain ⟨hx,hy⟩ := split (g := g) hn hu hl he (fun z => hsep _ _ z hg')
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hx
    · exact ih ht hgT hy q hq

end LatticeStationarity
