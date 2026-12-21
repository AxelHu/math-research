import PhaseDetection.RefinementBasic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Saturated matchings in a code of bounded agreement

If any two distinct words agree in at most r positions, a pair of matched
m-row tables with different row statistics requires at most rm positions.
At equality, all pairs of opposite rows meet exactly r times and all
matches are forced. No interpolation or characteristic assumption is needed.
-/

namespace ConicDetection

open Finset PhaseDetection.Refinement

variable {I J V K : Type*} [Fintype I] [Fintype J] {r : ℕ}

section Incidences

variable [DecidableEq J]

private theorem incidence_count (s : I → Finset J) :
    (∑ i, #(s i)) = ∑ t, #{i | t ∈ s i} := by
  simp_rw [card_filter]
  rw [sum_comm]
  simp

private theorem cover_bounds (s : I → Finset J) (small : ∀ i, #(s i) ≤ r)
    (cover : ∀ t, ∃ i, t ∈ s i) :
    Fintype.card J ≤ ∑ i, #(s i) ∧ (∑ i, #(s i)) ≤ Fintype.card I * r := by
  constructor
  · rw [incidence_count]
    calc
      Fintype.card J = ∑ _ : J, 1 := by simp
      _ ≤ _ := sum_le_sum fun t _ => by
        obtain ⟨i, hi⟩ := cover t
        exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  · simpa using sum_le_sum (s := univ) (fun i _ => small i)

private theorem tight_cover (s : I → Finset J) (small : ∀ i, #(s i) ≤ r)
    (cover : ∀ t, ∃ i, t ∈ s i) (tight : Fintype.card J = Fintype.card I * r) :
    (∀ i, #(s i) = r) ∧ (∀ t i k, t ∈ s i → t ∈ s k → i = k) := by
  obtain ⟨lo, hi⟩ := cover_bounds s small cover
  have he : (∑ i, #(s i)) = Fintype.card J := le_antisymm (hi.trans_eq tight.symm) lo
  constructor
  · have hu := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => small i)).mp
      (by simpa using he.trans tight)
    exact fun i => hu i (mem_univ _)
  · have hlo : ∀ t ∈ univ, 1 ≤ #{i | t ∈ s i} := by
      intro t _
      obtain ⟨i, hi⟩ := cover t
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    rw [incidence_count] at he
    have hu := (sum_eq_sum_iff_of_le hlo).mp (by simpa using he.symm)
    intro t i k hi hk
    exact card_le_one.mp (hu t (mem_univ _)).symm.le
      i (mem_filter.mpr ⟨mem_univ _, hi⟩) k (mem_filter.mpr ⟨mem_univ _, hk⟩)

end Incidences

section Multiplicity

variable [DecidableEq V] {A : Type*} [AddCommMonoid A]

private theorem sum_by_value (X : I → V) (s : Finset V) (f : V → A)
    (hs : ∀ i, X i ∈ s) :
    (∑ i, f (X i)) = ∑ x ∈ s, (#{i | X i = x}) • f x := by
  have hm : (↑(univ : Finset I) : Set I).MapsTo X s := fun i _ => hs i
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_const]
  exact sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2

/-- An unequal additive statistic forces a row value in surplus on the left. -/
theorem exists_surplus (X Y : I → V) (f : V → A)
    (hne : (∑ i, f (X i)) ≠ ∑ i, f (Y i)) :
    ∃ x, #{i | Y i = x} < #{i | X i = x} := by
  let s := univ.image X ∪ univ.image Y
  have hx : ∀ i, X i ∈ s := fun i => mem_union_left _ (mem_image_of_mem X (mem_univ i))
  have hy : ∀ i, Y i ∈ s := fun i => mem_union_right _ (mem_image_of_mem Y (mem_univ i))
  by_contra! h
  have he : (∑ x ∈ s, #{i | X i = x}) = ∑ x ∈ s, #{i | Y i = x} :=
    (card_eq_sum_card_fiberwise (s := univ) (t := s) (f := X) (fun i _ => hx i)).symm.trans
      (card_eq_sum_card_fiberwise (s := univ) (t := s) (f := Y) (fun i _ => hy i))
  have eq := (sum_eq_sum_iff_of_le (s := s) (fun x _ => h x)).mp he
  apply hne
  rw [sum_by_value X s f hx, sum_by_value Y s f hy]
  exact sum_congr rfl fun x hxs => by rw [eq x hxs]

end Multiplicity

variable [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
variable {L : J → V →ₗ[K] K} {π τ : J → Equiv.Perm I}
variable {X Y : I → V} {Q : QuadraticForm K V}

/-- Positions where two words give the same symbol. -/
def hits (L : J → V →ₗ[K] K) (x y : V) : Finset J := {t | L t x = L t y}

@[simp]
theorem mem_hits {x y : V} {t : J} : t ∈ hits L x y ↔ L t x = L t y := by
  simp [hits]

/-- Pairwise agreement bound for the evaluation code. -/
def Agreement (L : J → V →ₗ[K] K) (r : ℕ) : Prop :=
  ∀ x y, x ≠ y → #(hits L x y) ≤ r

private theorem surplus_cover (hL : Agreement L r) (hm : Match L π τ X Y)
    (hd : defect Q X Y ≠ 0) :
    ∃ (x : V) (s : I → Finset J), (∃ i, X i = x) ∧ (∀ i, #(s i) ≤ r) ∧
      (∀ t, ∃ i, t ∈ s i) ∧
      (∀ i t, t ∈ s i ↔ Y i ≠ x ∧ L t (Y i) = L t x) := by
  classical
  obtain ⟨x, hx⟩ := exists_surplus X Y Q (sub_ne_zero.mp hd)
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hx)
  let s := fun k => if Y k = x then ∅ else hits L (Y k) x
  have hs : ∀ i t, t ∈ s i ↔ Y i ≠ x ∧ L t (Y i) = L t x := by
    intro k t
    by_cases he : Y k = x <;> simp [s, he]
  refine ⟨x, s, ⟨i, (mem_filter.mp hi).2⟩, ?_, ?_, hs⟩
  · intro k
    by_cases he : Y k = x
    · simp [s, he]
    · simpa [s, he] using hL (Y k) x he
  · intro t
    by_contra! h
    apply hx.not_ge
    apply card_le_card_of_injOn (π t).symm _ (π t).symm.injective.injOn
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hy
    apply h ((π t).symm a)
    refine (hs _ _).mpr ⟨hy, ?_⟩
    rw [(hm t _).1, Equiv.apply_symm_apply, (mem_filter.mp ha).2]

/-- The interpolation lower bound, using only the code distance. -/
theorem site_bound (hL : Agreement L r) (hm : Match L π τ X Y)
    (hd : defect Q X Y ≠ 0) : Fintype.card J ≤ Fintype.card I * r := by
  classical
  obtain ⟨_, s, _, small, cover, _⟩ := surplus_cover hL hm hd
  exact (cover_bounds s small cover).1.trans (cover_bounds s small cover).2

/-- At saturation a common row is impossible. -/
theorem disjoint_rows (hL : Agreement L r) (hr : 0 < r)
    (tight : Fintype.card J = Fintype.card I * r)
    (hm : Match L π τ X Y) (hd : defect Q X Y ≠ 0) : ∀ i j, X i ≠ Y j := by
  classical
  obtain ⟨x, s, ⟨a, ha⟩, small, cover, hs⟩ := surplus_cover hL hm hd
  obtain ⟨size, unique⟩ := tight_cover s small cover tight
  have hne : ∀ j, Y j ≠ x := by
    intro j
    obtain ⟨t, ht⟩ := card_pos.mp (hr.trans_eq (size j).symm)
    exact ((hs j t).mp ht).1
  intro i j he
  obtain ⟨t, ht⟩ := card_pos.mp (hr.trans_eq (size j).symm)
  have hx : L t (X i) = L t x := he.symm ▸ ((hs j t).mp ht).2
  have hu : ∀ k, L t (X k) = L t x → k = π t j := by
    intro k hk
    have hmem : t ∈ s ((π t).symm k) := by
      refine (hs _ _).mpr ⟨hne _, ?_⟩
      rw [(hm t _).1, Equiv.apply_symm_apply, hk]
    exact (π t).symm_apply_eq.mp (unique t _ _ hmem ht)
  have hia := (hu i hx).trans (hu a (congrArg (L t) ha)).symm
  exact hne j (he.symm.trans ((congrArg X hia).trans ha))

/-- Each cell has r meetings. At any one site the matched row is unique. -/
theorem saturated_cells (hL : Agreement L r) (hr : 0 < r)
    (tight : Fintype.card J = Fintype.card I * r)
    (hm : Match L π τ X Y) (hd : defect Q X Y ≠ 0) :
    (∀ i j, #(hits L (X i) (Y j)) = r) ∧
    (∀ t i j, L t (X i) = L t (Y j) → i = π t j) := by
  classical
  have disj := disjoint_rows hL hr tight hm hd
  have all (j : I) := tight_cover (fun i => hits L (X i) (Y j))
    (fun i => hL _ _ (disj i j))
    (fun t => ⟨π t j, mem_hits.mpr (hm t j).1.symm⟩) tight
  exact ⟨fun i j => (all j).1 i, fun t i j he =>
    (all j).2 t i _ (mem_hits.mpr he) (mem_hits.mpr (hm t j).1.symm)⟩

/-- In particular a second party at the same site cannot use a different permutation. -/
theorem twins_equal (hL : Agreement L r) (hr : 0 < r)
    (tight : Fintype.card J = Fintype.card I * r)
    (hm : Match L π τ X Y) (hd : defect Q X Y ≠ 0) : τ = π := by
  funext t
  ext i
  exact (saturated_cells hL hr tight hm hd).2 t _ i (hm t i).2.symm

end ConicDetection
