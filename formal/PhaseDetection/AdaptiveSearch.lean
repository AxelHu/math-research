import PhaseDetection.SparseQueries

/-!
# The exact adaptive cost of projective identification

The initial set includes zero. Each query asks whether one linear
form vanishes. The two subtrees may make different subsequent choices.
-/

namespace PhaseDetection.Search

open Finset
open scoped Classical

variable (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- There exists a correct decision tree of depth at most n for S. -/
inductive Finds : Set V → ℕ → Prop where
  | done {S : Set V} {n : ℕ}
      (unique : ∀ x ∈ S, ∀ y ∈ S, ∃ c : F, c ≠ 0 ∧ x = c • y) : Finds S n
  | ask {S : Set V} {n : ℕ} (l : V →ₗ[F] F)
      (yes : Finds {x | x ∈ S ∧ l x = 0} n)
      (no : Finds {x | x ∈ S ∧ l x ≠ 0} n) : Finds S (n+1)

variable {F}

theorem Finds.weaken {S : Set V} {n : ℕ} (t : Finds F S n) {T : Set V} {m : ℕ}
    (sub : T ⊆ S) (le : n ≤ m) : Finds F T m := by
  induction t generalizing T m with
  | done h => exact .done (fun x hx y hy => h x (sub hx) y (sub hy))
  | ask l _ _ ih0 ih1 =>
    cases m with
    | zero => omega
    | succ m =>
      refine .ask l (ih0 ?_ (by omega)) (ih1 ?_ (by omega))
      · exact fun _ hx => ⟨sub hx.1, hx.2⟩
      · exact fun _ hx => ⟨sub hx.1, hx.2⟩

variable [Fintype F] [FiniteDimensional F V]

/-- The adversary prefers the nonzero branch whenever possible.
Only these answers are charged in the lower bound. -/
theorem path_bound [Nontrivial V] {S : Set V} {n : ℕ} (t : Finds F S n)
    (s : Finset (V →ₗ[F] F)) (survive : S.Nonempty)
    (state : ∀ x : V, x ∈ S ↔ ∀ l ∈ s, l x ≠ 0) :
    1 + (Fintype.card F - 1) * (Module.finrank F V - 1) ≤ s.card + n := by
  induction t generalizing s with
  | @done S n h =>
    have hs : s.Nonempty := by
      by_contra! hem
      have full (x : V) : x ∈ S := (state x).mpr (by simp [hem])
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      obtain ⟨c, _, he⟩ := h v (full v) 0 (full 0)
      exact hv (by simpa using he)
    obtain ⟨e, he⟩ := survive
    refine (surviving_line s id e hs ((state e).mp he) ?_).trans (Nat.le_add_right _ n)
    intro x hx
    obtain ⟨c, _, hc⟩ := h x ((state x).mpr hx) e he
    exact ⟨c, hc⟩
  | @ask S n l _ _ ih0 ih1 =>
    by_cases good : ∃ x ∈ S, l x ≠ 0
    · obtain ⟨x, hx, hn⟩ := good
      have b := ih1 (insert l s) ⟨x, hx, hn⟩ (by
        intro y
        simp only [Set.mem_setOf_eq, state, forall_mem_insert, and_comm])
      have size := card_insert_le l s
      omega
    · push Not at good
      obtain ⟨x, hx⟩ := survive
      have b := ih0 s ⟨x, hx, good x hx⟩ (fun y =>
        (and_iff_left_of_imp (good y)).trans (state y))
      omega

theorem adaptive_lower [Nontrivial V] {n : ℕ} (t : Finds F (Set.univ : Set V) n) :
    1 + (Fintype.card F - 1) * (Module.finrank F V - 1) ≤ n := by
  simpa using path_bound t ∅ Set.univ_nonempty (by simp)

omit [Fintype F] [FiniteDimensional F V] in
/-- Query nonzero ratios one at a time, with zero as the default. -/
theorem read_ratios (a b : V →ₗ[F] F) (n : ℕ) (t : Finset F) (S : Set V)
    (poss : ∀ x ∈ S, b x = 0 ∨ ∃ c ∈ t, b x = c * a x)
    (cont : ∀ c : F, Finds F {x | x ∈ S ∧ b x = c * a x} n) :
    Finds F S (n + t.card) := by
  induction t using Finset.induction_on generalizing S with
  | empty =>
    rw [card_empty, add_zero]
    apply (cont 0).weaken _ le_rfl
    intro x hx
    refine ⟨hx, ?_⟩
    simpa using poss x hx
  | @insert c t hc ih =>
    rw [card_insert_of_notMem hc, ← Nat.add_assoc]
    have eq (x : V) : (b - c • a) x = 0 ↔ b x = c * a x := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
    apply Finds.ask (b - c • a)
    · exact (cont c).weaken (fun x hx => ⟨hx.1, (eq x).mp hx.2⟩) (Nat.le_add_right _ _)
    · apply ih
      · intro x hx
        rcases poss x hx.1 with h | ⟨d, hd, he⟩
        · exact .inl h
        rcases mem_insert.mp hd with rfl | h
        · exact (hx.2 ((eq x).mpr he)).elim
        · exact .inr ⟨d, h, he⟩
      · intro d
        exact (cont d).weaken (fun _ hx => ⟨hx.1.1, hx.2⟩) le_rfl

variable {I : Type*}

omit [FiniteDimensional F V] in
/-- Once a pivot is known to be nonzero, each further coordinate costs
at most q−1 zero tests. -/
theorem after_pivot (l : I → V →ₗ[F] F) (a : V →ₗ[F] F) (t : Finset I) (S : Set V)
    (ha : ∀ x ∈ S, a x ≠ 0)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ∀ c : F, a x = c * a y →
      (∀ i ∈ t, l i x = c * l i y) → x = c • y) :
    Finds F S ((Fintype.card F - 1) * t.card) := by
  induction t using Finset.induction_on generalizing S with
  | empty =>
    apply Finds.done
    intro x hx y hy
    exact ⟨a x / a y, div_ne_zero (ha x hx) (ha y hy),
      sep x hx y hy _ (div_mul_cancel₀ _ (ha y hy)).symm (by simp)⟩
  | @insert i t hi ih =>
    rw [card_insert_of_notMem hi, Nat.mul_add, Nat.mul_one]
    have card : (univ.erase (0 : F)).card = Fintype.card F - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
    refine (read_ratios a (l i) ((Fintype.card F - 1) * t.card) (univ.erase 0) S ?_ ?_).weaken
      (Set.Subset.refl _) (by rw [card])
    · intro x hx
      by_cases hz : l i x = 0
      · exact .inl hz
      exact .inr ⟨l i x / a x, mem_erase.mpr ⟨div_ne_zero hz (ha x hx), mem_univ _⟩,
        (div_mul_cancel₀ _ (ha x hx)).symm⟩
    · intro b
      apply ih _ (fun x hx => ha x hx.1)
      intro x hx y hy c he hr
      apply sep x hx.1 y hy.1 c he
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · rw [hx.2, hy.2, he, mul_left_comm]
      · exact hr j h

/-- An empty list has zero cost. -/
def budget (q h : ℕ) : ℕ :=
  if h = 0 then 0 else (q-1) * (h-1) + 1

private theorem budget_le {q : ℕ} (hq : 1 < q) (h : ℕ) :
    budget q h ≤ (q-1) * h := by
  cases h with
  | zero => simp [budget]
  | succ h =>
    simp only [budget, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [Nat.mul_succ]
    omega

omit [FiniteDimensional F V] in
/-- Inspect coordinates until a pivot is found, then read ratios. -/
theorem find_pivot (l : I → V →ₗ[F] F) (t : Finset I) (S : Set V)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ∀ c : F, (∀ i ∈ t, l i x = c * l i y) → x = c • y) :
    Finds F S (budget (Fintype.card F) t.card) := by
  induction t using Finset.induction_on generalizing S with
  | empty =>
    exact Finds.done fun x hx y hy => ⟨1, one_ne_zero, sep x hx y hy 1 (by simp)⟩
  | @insert i t hi ih =>
    rw [card_insert_of_notMem hi]
    simp only [budget, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    apply Finds.ask (l i)
    · refine (ih {x | x ∈ S ∧ l i x = 0} ?_).weaken (Set.Subset.refl _)
        (budget_le Fintype.one_lt_card _)
      intro x hx y hy c he
      apply sep x hx.1 y hy.1
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · rw [hx.2, hy.2, mul_zero]
      · exact he j h
    · apply after_pivot l (l i) t _ (fun _ hx => hx.2)
      intro x hx y hy c hc he
      apply sep x hx.1 y hy.1
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · exact hc
      · exact he j h

/-- Exact adaptive query complexity, including the zero vector. -/
theorem adaptive_iff [Nontrivial V] (n : ℕ) :
    Finds F (Set.univ : Set V) n ↔
      1 + (Fintype.card F - 1) * (Module.finrank F V - 1) ≤ n := by
  refine ⟨adaptive_lower, fun hn => ?_⟩
  let b := Module.finBasis F V
  let l := fun i => b.coord i
  have sep : ∀ x ∈ (Set.univ : Set V), ∀ y ∈ (Set.univ : Set V), ∀ c : F,
      (∀ i ∈ univ, l i x = c * l i y) → x = c • y := by
    intro x _ y _ c hs
    apply b.ext_elem
    intro i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact hs i (mem_univ _)
  apply (find_pivot l univ Set.univ sep).weaken (Set.Subset.refl _)
  rw [card_univ, Fintype.card_fin, budget, if_neg (Module.finrank_pos (R := F) (M := V)).ne',
    Nat.add_comm]
  exact hn

end PhaseDetection.Search
