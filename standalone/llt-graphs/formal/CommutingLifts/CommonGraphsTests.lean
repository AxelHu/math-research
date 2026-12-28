module
public import CommutingLifts.CommonGraphsTwo
public import CommutingLifts.CommonGraphsMotif

/-!
# Degree and endpoint-deletion tests on independent covers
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

def runEdges (G : Net V) (s : Finset V) (f : V → V → ℕ) :=
  ∑ x ∈ s, ∑ y ∈ s, if x < y ∧ G.Adj x y then f x y else 0

def marked (G : Net V) (s : Finset V) (j : ℕ) :=
  G.runEdges s (fun x y => if G.size (drop s x y) = j then 1 else 0)

def partners (G : Net V) (s : Finset V) :=
  G.runEdges s (fun x y => G.size (drop s x y))

def removed (G : Net V) (s : Finset V) (j : ℕ) :=
  (s.filter fun v => G.size (s.erase v) = j).card

theorem size_as_sum (G : Net V) (s : Finset V) :
    G.size s = G.runEdges s (fun _ _ => 1) := by
  unfold size tally runEdges
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> rfl

theorem sum_removed (G : Net V) (s : Finset V) (j : ℕ) :
    G.removed s j = ∑ v ∈ s, if G.size (s.erase v)=j then 1 else 0 := by
  simp [removed,sum_boole]

theorem degree_test (hu : u ∈ s) (j : ℕ) :
    G.size (s.erase u)=j ↔ j + G.degree s u = G.size s := by
  have := G.size_delete hu
  omega

theorem size_test (e : G.Link s u v) (j : ℕ) :
    G.size (drop s u v)=j ↔ j + G.degree s u + G.degree s v = G.size s + 1 := by
  have := edge_drop e
  omega

omit [LinearOrder V] in
theorem nb_reciprocal (hu : u ∈ s) (hv : v ∈ s) :
    v ∈ G.nb s u ↔ u ∈ G.nb s v := by simp [hu,hv,G.swap (u:=u) (v:=v)]

theorem Basis.other_side (h : G.Basis s t) (hu : u ∈ s) (ht : u ∉ t) :
    G.nb s u = t.filter fun x => u ∈ G.nb s x := by
  ext x
  simp only [mem_filter,mem_nb]
  constructor
  · intro e
    exact ⟨(h.cover (show G.Link s u x from ⟨hu,e.1,e.2⟩)).resolve_left ht,hu,G.flip e.2⟩
  exact fun e => ⟨h.sub e.1,G.flip e.2.2⟩

theorem Basis.weighted (h : G.Basis s t) (f : V → V → ℕ)
    (hs : ∀ x y, f x y = f y x) :
    G.runEdges s f = ∑ x ∈ t, ∑ y ∈ G.nb s x, f x y := by
  have aux (p : V → V → Prop) [DecidableRel p] (hp : ∀ ⦃x y⦄, G.Link s x y → (p x y ↔ ¬ p y x)) :
      2 * (∑ x ∈ s, ∑ y ∈ s, if p x y ∧ G.Adj x y then f x y else 0) =
        ∑ x ∈ s, ∑ y ∈ s, if G.Adj x y then f x y else 0 := by
    rw [two_mul]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    by_cases he : G.Adj x y
    · have e := hp (x:=x) (y:=y) ⟨hx,hy,he⟩
      by_cases a : p y x <;> simp [he,G.flip he,e,a,hs y x]
    simp [he,show ¬G.Adj y x from mt G.flip he]
  have h₁ := aux (· < ·) (fun _ _ e =>
    lt_iff_not_ge.trans (not_congr (le_iff_lt_or_eq.trans (or_iff_left e.ne.symm))))
  have h₂ := aux (fun x _ => x ∈ t) (fun _ _ e => h.lossless e)
  have hc : (∑ x ∈ s, ∑ y ∈ s, if x ∈ t ∧ G.Adj x y then f x y else 0) =
      ∑ x ∈ t, ∑ y ∈ G.nb s x, f x y := by
    conv_rhs => lhs; rw [← inter_eq_right.mpr h.sub,← filter_mem_eq_inter]
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ t
    · simp [hx,nb,sum_filter]
    simp [hx]
  unfold runEdges
  omega

theorem Basis.marked (h : G.Basis s t) (j : ℕ) :
    G.marked s j = ∑ x ∈ t, ∑ y ∈ G.nb s x,
      if j + G.degree s x + G.degree s y = G.size s + 1 then 1 else 0 := by
  rw [Net.marked,h.weighted _ (fun x y => by rw [drop_symm])]
  apply sum_congr rfl
  intro x hx
  refine sum_congr rfl fun y hy => ?_
  have e : G.Link s x y := ⟨h.sub hx,(G.mem_nb.mp hy).1,(G.mem_nb.mp hy).2⟩
  simp only [size_test e]

theorem Basis.partners (h : G.Basis s t) :
    G.partners s = ∑ x ∈ t, ∑ y ∈ G.nb s x, G.size (drop s x y) := by
  rw [Net.partners,h.weighted _ (fun x y => by rw [drop_symm])]

end Net

end CommonGraphs

end
end CommutingLifts
