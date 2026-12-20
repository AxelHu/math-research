import AnalyticOverlaps.GuardTree

/-! A small connected graph with two chords. The root is always counted.
More edges than vertices is exactly rank at least two in a connected
multigraph, including loops and repeated endpoint pairs. -/

namespace AnalyticOverlaps.Guard
open Finset

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
variable (a b : E → V)

def HasCore (F : Finset E) (L : ℕ) : Prop :=
  ∃ (x : V) (P : Finset E), P ⊆ F ∧ P.card ≤ L ∧
    Attached a b x P ∧ (nodes a b x P).card < P.card

lemma connect_ends {S : Finset V} {H : Finset E} {x : V} {r : ℕ}
    (h : ∀ v ∈ S, reached a b x H r v)
    {e : E} (ha : a e ∈ S) (hb : b e ∈ S) :
    ∃ P : Finset E, P ⊆ H ∧ Attached a b x P ∧ P.card ≤ 2*r ∧
      a e ∈ nodes a b x P ∧ b e ∈ nodes a b x P := by
  obtain ⟨P,hP,hP',hc,hv⟩ := h (a e) ha
  obtain ⟨Q,hQ,hQ',hc',hv'⟩ := h (b e) hb
  exact ⟨P ∪ Q,union_subset hP hQ,hP'.union hQ',
    (card_union_le _ _).trans (by omega),
    nodes_mono a b x subset_union_left hv, nodes_mono a b x subset_union_right hv'⟩

lemma chord_nodes {P : Finset E} {x : V} {e : E}
    (ha : a e ∈ nodes a b x P) (hb : b e ∈ nodes a b x P) :
    nodes a b x (insert e P) = nodes a b x P := by
  rw [nodes_insert, insert_eq_of_mem hb, insert_eq_of_mem ha]

lemma chord_pair (F : Finset E) (x : V) (P : Finset E)
    (hP : P ⊆ F) (hA : Attached a b x P)
    {e f : E} (he : e ∈ F) (hf : f ∈ F) (hne : e ≠ f)
    (he' : e ∉ P) (hf' : f ∉ P)
    (ha : a e ∈ nodes a b x P) (hb : b e ∈ nodes a b x P)
    (hc : a f ∈ nodes a b x P) (hd : b f ∈ nodes a b x P)
    {L : ℕ} (hsize : P.card + 2 ≤ L) :
    HasCore a b F L := by
  have he'' : e ∉ insert f P := by simp [hne,he']
  have hnodes := chord_nodes a b hc hd
  rw [← hnodes] at ha hb
  have hn := chord_nodes a b ha hb
  have hcount : (insert e (insert f P)).card = P.card + 2 := by
    rw [card_insert_of_notMem he'', card_insert_of_notMem hf']
  refine ⟨x,insert e (insert f P),insert_subset he (insert_subset hf hP),hcount.le.trans hsize,
    (hA.add (Or.inl hc)).add (Or.inl ha),?_⟩
  rw [hn,hnodes,hcount]
  exact Nat.lt_succ_of_le hA.count

theorem core_of_ball (F : Finset E) {x : V} {r L : ℕ} (hr : 4*r+2 ≤ L)
    (hd : (neighborhood a b F x r).card <
      (interior a b F (neighborhood a b F x r)).card) :
    HasCore a b F L := by
  obtain ⟨H,hH,hcard,h⟩ := spanning a b x F r
  let S := neighborhood a b F x r
  let D := interior a b F S
  have hlt : 1 < (D \ H).card := by
    have hl := card_le_card (show D ⊆ (D \ H) ∪ H from by
      intro e he
      by_cases h : e ∈ H
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩))
    have hu := card_union_le (D \ H) H
    change S.card < D.card at hd
    change H.card + 1 ≤ S.card at hcard
    omega
  obtain ⟨e,he,f,hf,hne⟩ := one_lt_card.mp hlt
  obtain ⟨he1,he2,he3⟩ := (mem_interior e).mp (mem_sdiff.mp he).1
  obtain ⟨hf1,hf2,hf3⟩ := (mem_interior f).mp (mem_sdiff.mp hf).1
  obtain ⟨P,hP,hA,hc,ha,hb⟩ := connect_ends a b h he2 he3
  obtain ⟨Q,hQ,hB,hc',ha',hb'⟩ := connect_ends a b h hf2 hf3
  have sub := union_subset hP hQ
  exact chord_pair a b F x (P ∪ Q) (sub.trans hH) (hA.union hB)
    he1 hf1 hne (fun h => (mem_sdiff.mp he).2 (sub h)) (fun h => (mem_sdiff.mp hf).2 (sub h))
    (nodes_mono a b x subset_union_left ha) (nodes_mono a b x subset_union_left hb)
    (nodes_mono a b x subset_union_right ha') (nodes_mono a b x subset_union_right hb')
    (by have := card_union_le P Q; omega)

theorem core_of_mass [Fintype V] (F : Finset E) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {R : ℕ} (hR : 2^R * Fintype.card V < 3^R)
    (hd : 3 * (∑ v, w v) < 2 * ∑ e ∈ F, min (w (a e)) (w (b e))) :
    HasCore a b F (4*R+2) := by
  obtain ⟨S,hS⟩ := dense_of_weights a b F hw hd
  have hs : 2^R * S.card < 3^R :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_univ S)) hR
  obtain ⟨F',x,r,hF,hr,hball⟩ := dense_ball a b F S R hs hS
  obtain ⟨v,P,hP,hL,hA,hc⟩ := core_of_ball a b F' (by omega : 4*r+2 ≤ 4*R+2) hball
  exact ⟨v,P,hP.trans hF,hL,hA,hc⟩

end AnalyticOverlaps.Guard
