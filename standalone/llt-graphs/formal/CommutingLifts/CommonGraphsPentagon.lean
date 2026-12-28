module
public import CommutingLifts.CommonGraphsCycle

/-!
# Exclusion tests for a five-cycle with isolated vertices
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

theorem size_mono (G : Net V) (ht : t ⊆ s) : G.size t ≤ G.size s := by
  have h : ∑ x ∈ t, G.degree t x ≤ ∑ x ∈ s, G.degree s x := by
    apply le_trans _ (sum_le_sum_of_subset ht)
    apply sum_le_sum
    intro x _
    exact card_le_card (by rw [G.nb_inter ht]; exact inter_subset_left)
  rw [degree_sum,degree_sum] at h
  omega

namespace Five
variable {a b c d e : V} (p : G.Five s a b c d e) (hr : G.Rank s 2)
  (ht : G.TriangleFree s)

include p hr ht

theorem degrees : G.degree s a = 2 := by
  rw [degree,p.neighbours hr ht,card_pair p.eb.symm]

theorem on_cycle {x : V} (hx : x ∈ ({a,b,c,d,e} : Finset V)) :
    G.degree s x = 2 := by
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact p.degrees hr ht
  · exact p.rotate.degrees hr ht
  · exact p.rotate.rotate.degrees hr ht
  · exact p.rotate.rotate.rotate.degrees hr ht
  exact p.rotate.rotate.rotate.rotate.degrees hr ht

theorem edge_count : G.size s = 5 := by
  let W : Finset V := {a,b,c,d,e}
  have hsub : W ⊆ s := by
    intro x hx
    simp only [W,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact p.ab.left
    · exact p.bc.left
    · exact p.cd.left
    · exact p.de.left
    exact p.ea.left
  have he : ∑ x ∈ W, G.degree s x = ∑ x ∈ s, G.degree s x := by
    apply sum_subset hsub
    intro x hx hno
    by_contra! hn
    obtain ⟨y,e⟩ := exists_neighbour hx (Nat.pos_of_ne_zero hn)
    exact hno (p.contains hr e)
  rw [sum_congr rfl (fun x h => p.on_cycle hr ht h),degree_sum,sum_const] at he
  change W.card • (2:ℕ) = _ at he
  rw [show W.card=5 from p.vertices] at he
  change 10 = G.size s + G.size s at he
  omega

theorem deletion (hu : u ∈ s) : 3 ≤ G.size (s.erase u) := by
  have he := G.size_delete hu
  rw [p.edge_count hr ht] at he
  by_cases hn : 0 < G.degree s u
  · obtain ⟨y,e⟩ := exists_neighbour hu hn
    rw [p.on_cycle hr ht (p.contains hr e)] at he
    omega
  omega

theorem sparse {U : Finset V} (hs : U ⊆ s) {j : ℕ}
    (hj : 2 ≤ j) (hc : U.card = j+2) : G.size U < 2*j := by
  by_cases hl : 3 ≤ j
  · have := G.size_mono hs
    have := p.edge_count hr ht
    omega
  obtain rfl : j = 2 := by omega
  have hsmall : ¬({a,b,c,d,e} : Finset V) ⊆ U := by
    intro h
    have he := card_le_card h
    rw [p.vertices] at he
    omega
  obtain ⟨x,hx,hn⟩ := not_subset.mp hsmall
  have hd := p.on_cycle hr ht hx
  have hx' : x ∈ s := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact p.ab.left
    · exact p.bc.left
    · exact p.cd.left
    · exact p.de.left
    exact p.ea.left
  have hu : U ⊆ s.erase x :=
    fun z hz => mem_erase.mpr ⟨fun eq => hn (eq ▸ hz),hs hz⟩
  have hh := G.size_delete hx'
  rw [hd,p.edge_count hr ht] at hh
  have := G.size_mono hu
  omega

end Five

end Net

end CommonGraphs

end
end CommutingLifts
