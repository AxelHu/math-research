import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Selection by arrival depth

The finite selection argument of Section 3. A candidate consists of the
start of a possible replacement and the depth where its size is known.
The scan tests each entry against previously retained entries. The input
in the paper is ordered by increasing depth, then increasing start.
The packing estimate itself holds in any order.
-/

open Finset

namespace LocalizedPerturbations

/-- Both coordinates are in the original address, before any substitutions. -/
structure Candidate where
  start : ℕ
  depth : ℕ
  deriving DecidableEq

/-- Two occurrences closer than the word length overlap. -/
def overlap (ℓ : ℕ) (x y : Candidate) : Prop :=
  x.start < y.start + ℓ ∧ y.start < x.start + ℓ

/-- Depth separation must be strictly greater than the buffer. -/
def near (B : ℕ) (x y : Candidate) : Prop :=
  x.depth ≤ y.depth + B ∧ y.depth ≤ x.depth + B

def conflict (ℓ B : ℕ) (x y : Candidate) : Prop :=
  overlap ℓ x y ∨ near B x y

instance (ℓ B : ℕ) (x y : Candidate) : Decidable (conflict ℓ B x y) := by
  unfold conflict overlap near
  infer_instance

private lemma conflict_self (ℓ B : ℕ) (x : Candidate) : conflict ℓ B x x := by
  right
  unfold near
  omega

private lemma conflict_symm {ℓ B : ℕ} {x y : Candidate}
    (h : conflict ℓ B x y) : conflict ℓ B y x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

def step (ℓ B : ℕ) (s : Finset Candidate) (x : Candidate) : Finset Candidate :=
  if ∃ y ∈ s, conflict ℓ B x y then s else insert x s

/-- No future candidates enter a decision. -/
def greedy (ℓ B : ℕ) (xs : List Candidate) : Finset Candidate :=
  xs.foldl (step ℓ B) ∅

/-- The selected entries come from the list, are mutually admissible,
and account for all original candidates, including themselves. -/
theorem greedy_spec (ℓ B : ℕ) (xs : List Candidate) :
    greedy ℓ B xs ⊆ xs.toFinset ∧
    (∀ x ∈ greedy ℓ B xs, ∀ y ∈ greedy ℓ B xs, x ≠ y → ¬ conflict ℓ B x y) ∧
    ∀ x ∈ xs.toFinset, ∃ y ∈ greedy ℓ B xs, conflict ℓ B x y := by
  induction xs using List.reverseRecOn with
  | nil => simp [greedy]
  | append_singleton xs z ih =>
    obtain ⟨hsub, hpair, hcover⟩ := ih
    have rec_step : greedy ℓ B (xs ++ [z]) = step ℓ B (greedy ℓ B xs) z := by
      simp [greedy]
    rw [rec_step, List.toFinset_append]
    have hmem (x : Candidate) : x ∈ xs.toFinset ∪ [z].toFinset ↔ x ∈ xs.toFinset ∨ x = z := by
      simp [or_comm]
    unfold step
    split_ifs with hz
    · refine ⟨fun x hx => (hmem x).mpr (.inl (hsub hx)), hpair, ?_⟩
      intro x hx
      rcases (hmem x).mp hx with h | rfl
      · exact hcover x h
      · exact hz
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx
        apply (hmem x).mpr
        rcases mem_insert.mp hx with h | h
        · exact Or.inr h
        · exact Or.inl (hsub h)
      · intro x hx y hy hne hxy
        rcases mem_insert.mp hx with rfl | hx'
        · rcases mem_insert.mp hy with rfl | hy
          · exact hne rfl
          · exact hz ⟨y, hy, hxy⟩
        · rcases mem_insert.mp hy with rfl | hy
          · exact hz ⟨x, hx', conflict_symm hxy⟩
          · exact hpair x hx' y hy hne hxy
      · intro x hx
        rcases (hmem x).mp hx with h | rfl
        · obtain ⟨y, hy, hxy⟩ := hcover x h
          exact ⟨y, mem_insert_of_mem hy, hxy⟩
        · exact ⟨x, mem_insert_self _ _, conflict_self _ _ _⟩

private lemma scan_bounds (ℓ B : ℕ) (xs : List Candidate) (s : Finset Candidate) :
    s ⊆ xs.foldl (step ℓ B) s ∧ xs.foldl (step ℓ B) s ⊆ s ∪ xs.toFinset := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.toFinset_cons]
    obtain ⟨hlo, hhi⟩ := ih (step ℓ B s x)
    have hs : s ⊆ step ℓ B s x ∧ step ℓ B s x ⊆ insert x s := by
      unfold step
      split <;> simp
    refine ⟨hs.1.trans hlo, ?_⟩
    intro y hy
    rcases mem_union.mp (hhi hy) with h | h
    · rcases mem_insert.mp (hs.2 h) with rfl | h
      · exact mem_union.mpr (.inr (mem_insert_self _ _))
      · exact mem_union.mpr (.inl h)
    · exact mem_union.mpr (.inr (mem_insert_of_mem h))

/-- Once the candidates through depth `n` have been read, every continuation
with larger depths gives exactly the same decisions through `n`. -/
theorem through_depth (ℓ B n : ℕ) (xs ys : List Candidate)
    (hx : ∀ x ∈ xs, x.depth ≤ n) (hy : ∀ y ∈ ys, n < y.depth) :
    (greedy ℓ B (xs ++ ys)).filter (fun x => x.depth ≤ n) = greedy ℓ B xs := by
  have hs := scan_bounds ℓ B ys (greedy ℓ B xs)
  have heq : greedy ℓ B (xs ++ ys) = ys.foldl (step ℓ B) (greedy ℓ B xs) := by
    rw [greedy, List.foldl_append, greedy]
  rw [heq]
  ext x
  constructor
  · intro h
    obtain ⟨hm, hd⟩ := mem_filter.mp h
    rcases mem_union.mp (hs.2 hm) with h | h
    · exact h
    · exact False.elim ((hy x (List.mem_toFinset.mp h)).not_ge hd)
  · intro h
    exact mem_filter.mpr ⟨hs.1 h, hx x (List.mem_toFinset.mp ((greedy_spec ℓ B xs).1 h))⟩


/-- Ordered pairs, including the diagonal, at the doubled cutoffs.
For a list of distinct candidates this is the list length plus twice
the number of conflicting unordered pairs at these cutoffs. -/
def closePairs (ℓ B : ℕ) (s : Finset Candidate) : Finset (Candidate × Candidate) :=
  (s ×ˢ s).filter fun u => conflict (2 * ℓ) (2 * B) u.1 u.2

private lemma collision_count {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (hf : Set.MapsTo f s t) :
    s.card ^ 2 ≤ t.card * ((s ×ˢ s).filter fun u => f u.1 = f u.2).card := by
  let d := (s ×ˢ s).filter fun u => f u.1 = f u.2
  have hd : Set.MapsTo (fun u : α × α => f u.1) d t := by
    intro u hu
    exact hf (mem_product.mp (mem_filter.mp hu).1).1
  let count (i : β) := (s.filter fun x => f x = i).card
  have hs : s.card = ∑ i ∈ t, count i := card_eq_sum_card_fiberwise hf
  have hsum : d.card = ∑ i ∈ t, count i ^ 2 := by
    rw [card_eq_sum_card_fiberwise hd]
    refine sum_congr rfl fun i _ => ?_
    unfold count
    rw [sq, ← card_product]
    apply congrArg Finset.card
    ext u
    simp only [d, mem_filter, mem_product]
    grind
  change s.card ^ 2 ≤ t.card * d.card
  rw [hs, hsum]
  simpa using sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℕ)) count

private lemma assign {ℓ B : ℕ} (s t : Finset Candidate)
    (h : ∀ x ∈ s, ∃ y ∈ t, conflict ℓ B x y) :
    ∃ f : Candidate → Candidate × Bool,
      Set.MapsTo f s ↑(t ×ˢ (univ : Finset Bool)) ∧
      ∀ x ∈ s, ∀ y ∈ s, f x = f y → conflict (2 * ℓ) (2 * B) x y := by
  have hex (x : Candidate) :
      ∃ u : Candidate × Bool, x ∈ s →
        u.1 ∈ t ∧ ((u.2 = true ∧ overlap ℓ x u.1) ∨ (u.2 = false ∧ near B x u.1)) := by
    by_cases hx : x ∈ s
    · obtain ⟨y, hy, hxy⟩ := h x hx
      rcases hxy with he | hd
      · exact ⟨(y, true), fun _ => ⟨hy, Or.inl ⟨rfl, he⟩⟩⟩
      · exact ⟨(y, false), fun _ => ⟨hy, Or.inr ⟨rfl, hd⟩⟩⟩
    · exact ⟨(x, false), fun hm => (hx hm).elim⟩
  let f (x) := Classical.choose (hex x)
  have hf (x) (hx : x ∈ s) := Classical.choose_spec (hex x) hx
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    exact mem_product.mpr ⟨(hf x hx).1, mem_univ _⟩
  · intro x hx y hy heq
    have h₁ := (hf x hx).2
    have h₂ := (hf y hy).2
    unfold f at heq
    rw [heq] at h₁
    rcases h₁ with ⟨ha, h₁⟩ | ⟨ha, h₁⟩ <;>
      rcases h₂ with ⟨hb, h₂⟩ | ⟨hb, h₂⟩
    · left
      unfold overlap at *
      omega
    · simp [ha] at hb
    · simp [ha] at hb
    · right
      unfold near at *
      omega

/-- Finite count from the actual scan. Each rejected candidate is assigned
to a retained one and one of two reasons for rejection. A repeated entry
in the input is counted only once. -/
theorem greedy_count (ℓ B : ℕ) (xs : List Candidate) :
    xs.toFinset.card ^ 2 ≤
      2 * (greedy ℓ B xs).card * (closePairs ℓ B xs.toFinset).card := by
  obtain ⟨f, hf, hpair⟩ := assign xs.toFinset (greedy ℓ B xs) (greedy_spec ℓ B xs).2.2
  have h := collision_count xs.toFinset (greedy ℓ B xs ×ˢ (univ : Finset Bool)) f hf
  rw [card_product, card_univ, Fintype.card_bool, Nat.mul_comm _ 2] at h
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro u hu
  obtain ⟨hm, heq⟩ := mem_filter.mp hu
  obtain ⟨hx, hy⟩ := mem_product.mp hm
  exact mem_filter.mpr ⟨hm, hpair _ hx _ hy heq⟩


/-- Quantitative form used after the two count estimates in Section 3.
Here `n` is the depth horizon and `L` the extra lookahead in the
pair estimate. The theorem is finite and assumes no independence. -/
theorem retained_lower_bound (ℓ B : ℕ) (xs : List Candidate)
    {p n c C L : ℝ} (hp : 0 < p) (hn : 0 < n) (hc : 0 < c)
    (hC : 0 < C) (hL : 0 ≤ L)
    (hcount : c * p * n ≤ (xs.toFinset.card : ℝ))
    (hpairs : ((closePairs ℓ B xs.toFinset).card : ℝ) ≤ C * p * n * (1 + p * L)) :
    c ^ 2 * p * n / (2 * C * (1 + p * L)) ≤ ((greedy ℓ B xs).card : ℝ) := by
  have hscan :
      (xs.toFinset.card : ℝ) ^ 2 ≤
        2 * ((greedy ℓ B xs).card : ℝ) * ((closePairs ℓ B xs.toFinset).card : ℝ) := by
    exact_mod_cast greedy_count ℓ B xs
  apply (div_le_iff₀ (by positivity : 0 < 2 * C * (1 + p * L))).mpr
  apply (mul_le_mul_iff_left₀ (mul_pos hp hn)).mp
  calc
    _ = (c * p * n) ^ 2 := by ring
    _ ≤ (xs.toFinset.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hcount _
    _ ≤ _ := hscan
    _ ≤ 2 * ((greedy ℓ B xs).card : ℝ) * (C * p * n * (1 + p * L)) :=
      mul_le_mul_of_nonneg_left hpairs (by positivity)
    _ = _ := by ring

end LocalizedPerturbations
