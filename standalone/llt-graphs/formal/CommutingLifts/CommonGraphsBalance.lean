module
public import CommutingLifts.CommonGraphsWidth

/-!
# Pointwise inequalities behind the two-centre rigidity theorem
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

def hit (j k : ℕ) := if j = k then 1 else 0
def hot (k r : ℕ) := if k ≤ r then 1 else 0

def leftOne (G : Net V) (s : Finset V) :=
  G.removed s 1 + hot 2 (G.width s 2)

def rightOne (G : Net V) (s : Finset V) :=
  1 + 3 * hit (G.size s) 2

def leftTwo (G : Net V) (s : Finset V) :=
  2*G.size s + 2*hot 2 (G.width s 2) + 2*G.width s 2*G.size s

def rightTwo (G : Net V) (s : Finset V) :=
  G.partners s + 2 + 2*G.width s 2 + 2*G.width s 2*G.width s 2 +
    2*hot 2 (G.width s 2)*G.size s

def First (G : Net V) (s : Finset V) := G.leftOne s = G.rightOne s
def Second (G : Net V) (s : Finset V) := G.leftTwo s = G.rightTwo s

variable {a b c d e : V}

theorem Five.shortfall (p : G.Five s a b c d e) (h : G.Rank s 2)
    (t : G.TriangleFree s) : G.leftOne s < G.rightOne s := by
  have hh : G.removed s 1 = 0 := by
    rw [removed,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hs,hx⟩ := mem_filter.mp hx
    have := p.deletion h t hs
    omega
  rw [leftOne,rightOne,hh,p.edge_count h t,(p.width h t).value]
  decide

theorem Rank.basis_if_tight (h : G.Rank s 2) (t : G.TriangleFree s)
    (ht : G.First s) : ∃ a b, G.Two s a b := by
  rcases h.pair_or_five t with q|⟨a,b,c,d,e,q⟩
  · exact q
  exact ((q.shortfall h t).ne ht).elim

namespace Two

theorem light_tight (p : G.Two s a b) (ha : G.degree s a = 1)
    (hb : 1 ≤ G.degree s b) (hd : Disjoint (G.nb s a) (G.nb s b)) :
    G.First s ∧ G.Second s := by
  have he : G.nb s a ∩ G.nb s b = ∅ := disjoint_iff_inter_eq_empty.mp hd
  have hw : G.width s 2 = 0 := by rw [p.width,he,card_empty];rfl
  constructor
  · rw [First,leftOne,rightOne,p.count,hw,ha]
    by_cases h : G.degree s b = 1
    · rw [p.two_stars ha h hd,h];decide
    rw [p.one_star ha (by omega) hd]
    simp [hit,hot]
    omega
  have hp := p.partners
  rw [he,card_empty,ha] at hp
  simp only [Second,leftTwo,rightTwo,hw,p.count,ha,hot]
  simp at hp ⊢
  omega

theorem heavy (p : G.Two s a b) (ha : 2 ≤ G.degree s a) (hb : 2 ≤ G.degree s b) :
    G.leftOne s = hot 2 (G.width s 2) ∧ G.rightOne s = 1 := by
  rw [leftOne,rightOne,p.count,p.no_single ha hb]
  simp [hit,show G.degree s a + G.degree s b ≠ 2 by omega]

theorem high_of_first (p : G.Two s a b) (ha : 2 ≤ G.degree s a)
    (hb : 2 ≤ G.degree s b) (h : G.First s) :
    2 ≤ (G.nb s a ∩ G.nb s b).card := by
  obtain ⟨hx,hy⟩ := p.heavy ha hb
  rw [First,hx,hy,hot,p.width,truncate] at h
  split at h
  · assumption
  contradiction

theorem residual (p : G.Two s a b) (hh : 2 ≤ (G.nb s a ∩ G.nb s b).card) :
    G.rightTwo s = G.leftTwo s +
      2 * ((G.nb s a \ G.nb s b).card * (G.nb s b \ G.nb s a).card) := by
  have hp := p.partners
  have hx := card_sdiff_add_card_inter (G.nb s a) (G.nb s b)
  have hy := card_sdiff_add_card_inter (G.nb s b) (G.nb s a)
  rw [inter_comm (G.nb s b)] at hy
  rw [rightTwo,leftTwo,p.width,truncate,ite_eq_left hh,hot,ite_eq_left hh]
  rw [p.count]
  unfold degree at hp ⊢
  rw [← hx,← hy] at hp ⊢
  linarith

theorem ordered_start (p : G.Two s a b) (h : G.Rank s 2)
    (ha : G.degree s a ≤ G.degree s b) : G.leftOne s ≤ G.rightOne s := by
  obtain ⟨hx,hy⟩ := p.both h
  by_cases he : G.degree s a = 1
  · exact (p.light_tight he hy (p.light h he)).1.le
  obtain ⟨ht,hs⟩ := p.heavy (by omega) (by omega)
  rw [ht,hs,hot]
  split <;> decide

theorem ordered_next (p : G.Two s a b) (h : G.Rank s 2)
    (ha : G.degree s a ≤ G.degree s b) (ht : G.First s) :
    G.leftTwo s ≤ G.rightTwo s ∧
      (G.Second s → Allowed (G.nb s a) (G.nb s b)) := by
  obtain ⟨hx,hy⟩ := p.both h
  by_cases he : G.degree s a = 1
  · have hd := p.light h he
    exact ⟨(p.light_tight he hy hd).2.le,fun _ => .inl ⟨hd,.inl he⟩⟩
  have hh := p.high_of_first (by omega) (by omega) ht
  have heq := p.residual hh
  refine ⟨by omega,fun hf => .inr ⟨?_,?_,?_⟩⟩
  · change 2 ≤ G.degree s a;omega
  · change 2 ≤ G.degree s b;omega
  rw [Second] at hf
  have hzero : (G.nb s a \ G.nb s b).card * (G.nb s b \ G.nb s a).card = 0 := by omega
  simpa only [mul_eq_zero,card_eq_zero,sdiff_eq_empty_iff_subset] using hzero

end Two

end Net

end CommonGraphs

end
end CommutingLifts
