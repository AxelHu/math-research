module
public import CommutingLifts.CommonGraphsAlmost
public import CommutingLifts.CommonGraphsTests

/-!
# Two-centre graphs, one-vertex tests and two-edge matchings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} [LinearOrder V] {G : Net V}
variable {s t : Finset V} {u v w : V} {k : ℕ}

variable {a b : V}

theorem card_filter_pair {P : V → Prop} [DecidablePred P] (h : a ≠ b) :
    (({a,b} : Finset V).filter P).card =
      (if P a then 1 else 0) + (if P b then 1 else 0) := by
  rw [← sum_pair (f:=fun x => if P x then (1:ℕ) else 0) h,sum_boole,Nat.cast_id]

theorem one_vertex (G : Net V) (s : Finset V) (j : ℕ)
    (f : Finset V) (hf : f ⊆ s)
    (he : ∀ u ∈ s, G.size (s.erase u) = j ↔ u ∈ f) :
    G.removed s j = f.card := by
  unfold removed
  congr 1
  ext u
  rw [mem_filter]
  exact ⟨fun h => (he u h.1).mp h.2,fun h => ⟨hf h,(he u (hf h)).mpr h⟩⟩

namespace Two

theorem off_degree (p : G.Two s a b) (hu : u ∈ s) (ha : u ≠ a) (hb : u ≠ b) :
    G.degree s u = (if u ∈ G.nb s a then 1 else 0) +
      (if u ∈ G.nb s b then 1 else 0) := by
  have ht : u ∉ ({a,b} : Finset V) := by simp [ha,hb]
  rw [degree,p.basis.other_side hu ht,card_filter_pair p.ne]

theorem partners_at (p : G.Two s a b) :
    (∑ v ∈ G.nb s a, G.size (drop s a v)) + (G.nb s a ∩ G.nb s b).card =
     G.degree s a * G.degree s b := by
  have he : (G.nb s a ∩ G.nb s b).card =
      ∑ v ∈ G.nb s a, if v ∈ G.nb s b then 1 else 0 := by
    rw [sum_boole,filter_mem_eq_inter,Nat.cast_id]
  rw [he,← sum_add_distrib]
  trans ∑ _ ∈ G.nb s a, G.degree s b
  · refine sum_congr rfl fun v hv => ?_
    have e : G.Link s a v := ⟨p.left,(G.mem_nb.mp hv).1,(G.mem_nb.mp hv).2⟩
    have h := p.basis.without (u:=a) (by simp) e
    rw [erase_insert (by simp [p.ne])] at h
    rw [h.count,sum_singleton,degree,nb_remove_centre p.basis
      (u:=a) (w:=b) (by simp) (by simp)]
    by_cases hm : v ∈ G.nb s b
    · rw [ite_eq_left hm,card_erase_add_one hm];rfl
    rw [ite_eq_right hm,add_zero,erase_eq_of_notMem hm];rfl
  simp [degree]

theorem partners (p : G.Two s a b) :
    G.partners s + 2*(G.nb s a ∩ G.nb s b).card =
      2*(G.degree s a * G.degree s b) := by
  rw [p.basis.partners,sum_pair p.ne]
  have ha := p.partners_at
  have hb := p.symm.partners_at
  rw [inter_comm (G.nb s b),mul_comm] at hb
  omega

theorem no_single (p : G.Two s a b) (ha : 2 ≤ G.degree s a) (hb : 2 ≤ G.degree s b) :
    G.removed s 1 = 0 := by
  rw [removed,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hm,hh⟩ := mem_filter.mp hx
  rw [degree_test hm,p.count] at hh
  by_cases h : x = a
  · subst x;omega
  by_cases k : x = b
  · subst x;omega
  have := p.low hm h k
  omega

theorem one_star (p : G.Two s a b) (ha : G.degree s a = 1) (hb : 2 ≤ G.degree s b)
    (hd : Disjoint (G.nb s a) (G.nb s b)) : G.removed s 1 = 1 := by
  rw [one_vertex G s 1 {b} (singleton_subset_iff.mpr p.right) ?_,card_singleton]
  intro x hx
  rw [degree_test hx,p.count,mem_singleton,ha]
  by_cases k : x = b
  · subst x; simp
  by_cases h : x = a
  · subst x;rw [ha,iff_false_intro k,iff_false];omega
  rw [p.off_degree hx h k,iff_false_intro k,iff_false]
  have hdis : x ∈ G.nb s a → x ∈ G.nb s b → False := fun hh => Finset.disjoint_left.mp hd hh
  split_ifs <;> first | omega | exact (hdis ‹_› ‹_›).elim

theorem two_stars (p : G.Two s a b) (ha : G.degree s a = 1) (hb : G.degree s b = 1)
    (hd : Disjoint (G.nb s a) (G.nb s b)) : G.removed s 1 = 4 := by
  let T := ({a,b} : Finset V)
  have ht : Disjoint T (G.nb s a ∪ G.nb s b) := by
    rw [Finset.disjoint_left]
    intro x hx h
    rcases mem_union.mp h with hm|hm
    · exact p.basis.outside (by simp [T] : a ∈ T) hm hx
    exact p.basis.outside (by simp [T] : b ∈ T) hm hx
  have sub := union_subset p.basis.sub
    (union_subset (G.nb_sub (s:=s) (u:=a)) (G.nb_sub (s:=s) (u:=b)))
  rw [one_vertex G s 1 _ sub ?_,card_union_of_disjoint ht,card_pair p.ne,
    card_union_of_disjoint hd,show (G.nb s a).card=1 from ha,
    show (G.nb s b).card=1 from hb]
  intro x hx
  rw [degree_test hx,p.count,ha,hb]
  by_cases h : x = a
  · subst x;simp [ha]
  by_cases k : x = b
  · subst x;simp [hb]
  rw [p.off_degree hx h k]
  have hdis : x ∈ G.nb s a → x ∈ G.nb s b → False := fun hh => Finset.disjoint_left.mp hd hh
  simp only [mem_union,mem_insert,mem_singleton,h,k,false_or]
  split_ifs <;> simp_all

end Two

end Net

end CommonGraphs

end
end CommutingLifts
