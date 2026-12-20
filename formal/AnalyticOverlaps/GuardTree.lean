import AnalyticOverlaps.GuardBall

/-! A bounded radius ball has a thin spanning edge set. We work with
rooted connected sets of unoriented edge names. The public definition
retains both endpoints of a loop without giving it two edge names. -/

namespace AnalyticOverlaps.Guard
open Finset

variable {V E : Type*} [DecidableEq V] (a b : E → V) (x : V)

def nodes (P : Finset E) : Finset V := insert x (P.image a ∪ P.image b)

lemma mem_nodes {P : Finset E} (v : V) :
    v ∈ nodes a b x P ↔ v = x ∨ (∃ e ∈ P, a e = v) ∨ ∃ e ∈ P, b e = v := by
  simp only [nodes, mem_insert, mem_union, mem_image]

lemma nodes_mono {P Q : Finset E} (h : P ⊆ Q) : nodes a b x P ⊆ nodes a b x Q :=
  insert_subset_insert _ (union_subset_union (image_mono a h) (image_mono b h))

variable [DecidableEq E]

lemma nodes_insert (P : Finset E) (e : E) :
    nodes a b x (insert e P) = insert (a e) (insert (b e) (nodes a b x P)) := by
  ext v
  simp only [nodes, image_insert, mem_insert, mem_union]
  tauto

inductive Attached : Finset E → Prop
  | nil : Attached ∅
  | add {P : Finset E} {e : E} (h : Attached P)
      (ha : a e ∈ nodes a b x P ∨ b e ∈ nodes a b x P) : Attached (insert e P)

variable {a b x}

lemma Attached.union {P Q : Finset E} (hp : Attached a b x P) (hq : Attached a b x Q) :
    Attached a b x (P ∪ Q) := by
  induction hp with
  | nil => simpa using hq
  | @add P e _ h ih =>
    rw [insert_union]
    exact .add ih (h.imp (fun h' => nodes_mono a b x (subset_union_left (s₂ := Q)) h')
      (fun h' => nodes_mono a b x (subset_union_left (s₂ := Q)) h'))

lemma Attached.count {P : Finset E} (hp : Attached a b x P) :
    (nodes a b x P).card ≤ P.card + 1 := by
  induction hp with
  | nil => simp [nodes]
  | @add P e _ h ih =>
    by_cases he : e ∈ P
    · simpa only [insert_eq_of_mem he] using ih
    rw [nodes_insert, card_insert_of_notMem he]
    rcases h with h|h
    · rw [insert_eq_of_mem (mem_insert_of_mem h)]
      exact le_trans (card_insert_le _ _) (Nat.add_le_add_right ih 1)
    rw [insert_eq_of_mem h]
    exact le_trans (card_insert_le _ _) (Nat.add_le_add_right ih 1)

variable (a b x)

def adjacent (T : Finset V) (v : V) (e : E) :=
  (a e = v ∧ b e ∈ T) ∨ (b e = v ∧ a e ∈ T)

lemma choose_parents (F : Finset E) (T : Finset V) :
    ∃ D : Finset E, D ⊆ F ∧ D.card ≤ (grow a b F T \ T).card ∧
      ∀ v ∈ grow a b F T \ T, ∃ e ∈ D, adjacent a b T v e := by
  let A := grow a b F T \ T
  have h (v : A) : ∃ e ∈ F, adjacent a b T v.val e := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp v.property
    rw [grow] at h1
    rcases mem_union.mp h1 with h|h
    · rcases mem_union.mp h with h|h
      · exact (h2 h).elim
      obtain ⟨e,he,he'⟩ := mem_image.mp h
      exact ⟨e,(mem_filter.mp he).1, Or.inl ⟨he',(mem_filter.mp he).2⟩⟩
    obtain ⟨e,he,he'⟩ := mem_image.mp h
    exact ⟨e,(mem_filter.mp he).1, Or.inr ⟨he',(mem_filter.mp he).2⟩⟩
  choose f hf hg using h
  refine ⟨A.attach.image f, ?_, card_image_le.trans card_attach.le, ?_⟩
  · intro e he
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    exact hf u
  · intro v hv
    let u : A := ⟨v,hv⟩
    exact ⟨f u, mem_image_of_mem f (mem_attach A u),hg u⟩

def reached (H : Finset E) (r : ℕ) (v : V) :=
  ∃ P : Finset E, P ⊆ H ∧ Attached a b x P ∧ P.card ≤ r ∧ v ∈ nodes a b x P

lemma extend_reached {H T : Finset E} {S : Finset V} {r : ℕ}
    (hh : ∀ v ∈ S, reached a b x H r v)
    {v : V} {e : E} (he : e ∈ T) (h : adjacent a b S v e) :
    reached a b x (H ∪ T) (r+1) v := by
  obtain ⟨w,hw,hv,hw'⟩ : ∃ w ∈ S, (v = a e ∨ v = b e) ∧ (a e = w ∨ b e = w) := by
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨b e,h2,Or.inl h1.symm,Or.inr rfl⟩
    · exact ⟨a e,h2,Or.inr h1.symm,Or.inl rfl⟩
  obtain ⟨P,hP,hA,hr,hw⟩ := hh w hw
  refine ⟨insert e P, insert_subset (mem_union_right _ he)
    (hP.trans subset_union_left), .add hA ?_,
    (card_insert_le _ _).trans (Nat.add_le_add_right hr 1), ?_⟩
  · rcases hw' with h'|h'
    · exact Or.inl (by rw [h']; exact hw)
    · exact Or.inr (by rw [h']; exact hw)
  · rw [nodes_insert]
    simp only [mem_insert]
    exact hv.imp_right Or.inl

lemma spanning (F : Finset E) (r : ℕ) :
    ∃ H : Finset E, H ⊆ F ∧ H.card + 1 ≤ (neighborhood a b F x r).card ∧
      ∀ v ∈ neighborhood a b F x r, reached a b x H r v := by
  induction r with
  | zero =>
    refine ⟨∅,empty_subset _,by simp [neighborhood],?_⟩
    intro v hv
    have he : v = x := by simpa [neighborhood] using hv
    exact ⟨∅,subset_rfl,.nil,by simp,by simp [nodes,he]⟩
  | succ r ih =>
    obtain ⟨H,hH,hcard,hr⟩ := ih
    let T := neighborhood a b F x r
    obtain ⟨D,hD,hcount,hd⟩ := choose_parents a b F T
    rw [neighborhood]
    refine ⟨H ∪ D,union_subset hH hD,?_,?_⟩
    · have he := card_sdiff_of_subset (sub_grow a b F T)
      have hl := card_le_card (sub_grow a b F T)
      have hh := card_union_le H D
      change H.card + 1 ≤ T.card at hcard
      change _ ≤ (grow a b F T).card
      omega
    intro v hv
    by_cases h : v ∈ T
    · obtain ⟨P,hP,hA,hn,hv⟩ := hr v h
      exact ⟨P,hP.trans subset_union_left,hA,hn.trans (Nat.le_succ _),hv⟩
    obtain ⟨e,he,he'⟩ := hd v (mem_sdiff.mpr ⟨hv,h⟩)
    exact extend_reached a b x hr he he'

end AnalyticOverlaps.Guard
