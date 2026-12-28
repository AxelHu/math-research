module
public import CommutingLifts.CommonGraphsNet

/-!
# Edge counts by degrees on independent vertex covers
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

def tally (G : Net V) (s : Finset V) (p : V → V → Prop) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ s, if p x y ∧ G.Adj x y then 1 else 0

def size (G : Net V) (s : Finset V) := G.tally s (· < ·)

theorem nb_inter (G : Net V) (h : t ⊆ s) (x : V) :
    G.nb t x = G.nb s x ∩ t := by
  ext y
  simp only [mem_nb,mem_inter]
  exact ⟨fun e => ⟨⟨h e.1,e.2⟩,e.1⟩,fun e => ⟨e.2,e.1.2⟩⟩

theorem nb_diff (G : Net V) (s t : Finset V) (x : V) :
    G.nb (s \ t) x = G.nb s x \ t := by
  ext y
  simp [and_assoc,and_left_comm,and_comm]

omit [LinearOrder V] in
theorem tally_sum (G : Net V) (s : Finset V) (p : V → V → Prop)
    (hp : ∀ ⦃x y : V⦄, G.Link s x y → (p x y ↔ ¬p y x)) :
    G.tally s p + G.tally s p = ∑ x ∈ s, G.degree s x := by
  unfold tally
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [← sum_add_distrib]
  have hed : G.degree s x = ∑ y ∈ s, if G.Adj x y then 1 else 0 := by
    simp [degree,nb,sum_boole]
  rw [hed]
  apply sum_congr rfl
  intro y hy
  by_cases he : G.Adj x y
  · have e := hp (x:=x) (y:=y) ⟨hx,hy,he⟩
    by_cases a : p y x <;> simp [he,G.flip he,e,a]
  simp [he,show ¬G.Adj y x from mt G.flip he]

theorem degree_sum (G : Net V) (s : Finset V) :
    ∑ x ∈ s, G.degree s x = G.size s + G.size s :=
  (G.tally_sum s (· < ·) (fun _ _ h => lt_iff_not_ge.trans
    (not_congr (le_iff_lt_or_eq.trans (or_iff_left h.ne.symm))))).symm

omit [LinearOrder V] in
theorem Basis.lossless (h : G.Basis s t) (e : G.Link s u v) : u ∈ t ↔ v ∉ t := by
  refine ⟨fun a b => h.clean ⟨a,b,e.edge⟩,fun a => (h.cover e).resolve_right a⟩

theorem Basis.slice (h : G.Basis s t) {U : Finset V} (hs : U ⊆ s) :
    G.size U = ∑ x ∈ t, if x ∈ U then (G.nb s x ∩ U).card else 0 := by
  let p : V → V → Prop := fun x _ => x ∈ t
  have he := G.tally_sum U p (fun _ _ e => h.lossless (e.mono hs))
  rw [degree_sum] at he
  have ht : G.tally U p = G.size U := by omega
  rw [← ht]
  have hsum : G.tally U p = ∑ x ∈ U with x ∈ t, G.degree U x := by
    rw [tally,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ t
    · simp [p,hx,degree,nb,sum_boole]
    simp [p,hx]
  rw [hsum,filter_mem_eq_inter,inter_comm,← filter_mem_eq_inter,sum_filter]
  simp only [degree,G.nb_inter hs]

theorem Basis.count (h : G.Basis s t) :
    G.size s = ∑ x ∈ t, G.degree s x := by
  rw [h.slice (Subset.refl _)]
  refine sum_congr rfl fun x hx => ?_
  rw [ite_eq_left (h.sub hx),inter_eq_left.mpr G.nb_sub]
  rfl

theorem size_delete (G : Net V) (hu : u ∈ s) :
    G.size (s.erase u) + G.degree s u = G.size s := by
  have hd (v : V) (hv : v ∈ s.erase u) :
      G.degree s v = G.degree (s.erase u) v + (if G.Adj u v then 1 else 0) := by
    have eq : G.nb (s.erase u) v = (G.nb s v).erase u := by
      ext x
      simp [and_assoc]
    unfold degree
    rw [eq]
    by_cases he : G.Adj u v
    · rw [ite_eq_left he,card_erase_add_one (G.mem_nb.mpr ⟨hu,G.flip he⟩)]
    rw [ite_eq_right he,add_zero,erase_eq_of_notMem]
    exact fun m => he (G.flip (G.mem_nb.mp m).2)
  have hs := degree_sum G s
  rw [← sum_erase_add _ _ hu,sum_congr rfl hd,sum_add_distrib,degree_sum,
    sum_boole,Nat.cast_id] at hs
  have eq : {v ∈ s.erase u | G.Adj u v} = G.nb s u := by
    ext x
    simp only [mem_filter,mem_erase,mem_nb]
    exact ⟨fun e => ⟨e.1.2,e.2⟩,fun e => ⟨⟨(G.ne e.2).symm,e.1⟩,e.2⟩⟩
  rw [eq] at hs
  change G.size (s.erase u) + (G.nb s u).card = G.size s
  unfold degree at hs
  omega

end Net

end CommonGraphs

end
end CommutingLifts
