import AnalyticOverlaps.GuardDensity

/-! Expansion by combinatorial balls. A graph of density above 3/2
has a ball with more edges than vertices at logarithmic radius.
This avoids any regularity or simplicity assumption on the graph. -/

namespace AnalyticOverlaps.Guard
open Finset

variable {V E : Type*} [DecidableEq V] (a b : E → V)

def grow (F : Finset E) (S : Finset V) :=
  S ∪ (F.filter (fun e => b e ∈ S)).image a ∪ (F.filter (fun e => a e ∈ S)).image b

lemma sub_grow (F : Finset E) (S : Finset V) : S ⊆ grow a b F S := by
  intro v hv
  exact mem_union_left _ (mem_union_left _ hv)

lemma grow_left {F : Finset E} {S : Finset V} {e : E} (he : e ∈ F) (hb : b e ∈ S) :
    a e ∈ grow a b F S :=
  mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨he,hb⟩,rfl⟩))

lemma grow_right {F : Finset E} {S : Finset V} {e : E} (he : e ∈ F) (ha : a e ∈ S) :
    b e ∈ grow a b F S :=
  mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨he,ha⟩,rfl⟩)

def neighborhood (F : Finset E) (x : V) : ℕ → Finset V
  | 0 => {x}
  | r+1 => grow a b F (neighborhood F x r)

lemma ball_in {S : Finset V} {x : V} (hx : x ∈ S) (F : Finset E) (r : ℕ) :
    neighborhood a b (interior a b F S) x r ⊆ S := by
  induction r with
  | zero => simpa [neighborhood]
  | succ r ih =>
    intro v hv
    rw [neighborhood, grow] at hv
    rcases mem_union.mp hv with hv|hv
    · rcases mem_union.mp hv with hv|hv
      · exact ih hv
      obtain ⟨e,he,rfl⟩ := mem_image.mp hv
      exact ((mem_interior e).mp (mem_filter.mp he).1).2.1
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    exact ((mem_interior e).mp (mem_filter.mp he).1).2.2

lemma root_in (F : Finset E) (x : V) (r : ℕ) : x ∈ neighborhood a b F x r := by
  induction r with
  | zero => simp [neighborhood]
  | succ r ih => exact sub_grow _ _ _ _ ih

lemma small_growth (F : Finset E) (x : V) (R : ℕ)
    (h : 2^R * (neighborhood a b F x R).card < 3^R) :
    ∃ j < R, 2 * (neighborhood a b F x (j+1)).card ≤
        3 * (neighborhood a b F x j).card := by
  by_contra! hf
  have lower (r : ℕ) (hr : r ≤ R) : 3^r ≤ 2^r * (neighborhood a b F x r).card := by
    induction r with
    | zero => simp [neighborhood]
    | succ r ih =>
      have h1 := Nat.mul_le_mul_left (2^r) (hf r hr).le
      have h2 := Nat.mul_le_mul_left 3 (ih (by omega))
      rw [pow_succ, pow_succ]
      linarith
  exact h.not_ge (lower R le_rfl)

variable [DecidableEq E]

lemma peel_bound (F : Finset E) (S T : Finset V) :
    (interior a b F S).card ≤
      (interior a b F (S \ T)).card +
      (interior a b (interior a b F S) (grow a b (interior a b F S) T)).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro e he
  obtain ⟨hF,ha,hb⟩ := (mem_interior e).mp he
  by_cases h : a e ∈ T
  · exact mem_union_right _ ((mem_interior e).mpr
      ⟨he, sub_grow _ _ _ _ h, grow_right _ _ he h⟩)
  by_cases h' : b e ∈ T
  · exact mem_union_right _ ((mem_interior e).mpr
      ⟨he, grow_left _ _ he h', sub_grow _ _ _ _ h'⟩)
  exact mem_union_left _ ((mem_interior e).mpr
    ⟨hF, mem_sdiff.mpr ⟨ha,h⟩, mem_sdiff.mpr ⟨hb,h'⟩⟩)

/-- The graph inside S may change every time a ball is deleted. -/
theorem dense_ball (F : Finset E) (S : Finset V) (R : ℕ)
    (hR : 2^R * S.card < 3^R) (hd : 3*S.card < 2*(interior a b F S).card) :
    ∃ (F' : Finset E) (x : V) (r : ℕ), F' ⊆ F ∧ r ≤ R ∧
      let T := neighborhood a b F' x r
      T.card < (interior a b F' T).card := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  have hS : S.Nonempty := by
    by_contra! hn
    simp [hn,interior] at hd
  obtain ⟨x,hx⟩ := hS
  let F' := interior a b F S
  have hsize := Nat.mul_le_mul_left (2^R) (card_le_card (ball_in a b hx F R))
  obtain ⟨j,hj,hg⟩ := small_growth a b F' x R (lt_of_le_of_lt hsize hR)
  let T := neighborhood a b F' x j
  let T' := grow a b F' T
  have ht : T ⊆ S := ball_in a b hx F j
  by_cases h : T'.card < (interior a b F' T').card
  · exact ⟨F',x,j+1,filter_subset _ _,hj,h⟩
  have hsub : S \ T ⊂ S :=
    ⟨sdiff_subset, fun h' => (mem_sdiff.mp (h' hx)).2 (root_in a b F' x j)⟩
  apply ih (S \ T) hsub
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card hsub.1)) hR
  have hbound : (interior a b F S).card ≤
      (interior a b F (S \ T)).card + (interior a b F' T').card :=
    peel_bound a b F S T
  have hsize' : 2*T'.card ≤ 3*T.card := hg
  have he := card_sdiff_of_subset ht
  have hh := card_le_card ht
  omega

end AnalyticOverlaps.Guard
