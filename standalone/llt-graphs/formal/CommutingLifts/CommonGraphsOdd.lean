module
public import CommutingLifts.CommonGraphsWalk
public import CommutingLifts.CommonGraphsHall

/-!
# A short induced odd cycle or an independent cover
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical
variable {V : Type} {G : Net V} {s : Finset V} {n i j k : ℕ} {f : ℕ → V}

/-- A shortest odd closed walk in a finite restriction. -/
structure OddRing (G : Net V) (s : Finset V) (n : ℕ) (f : ℕ → V) : Prop where
  odd : n%2=1
  close : f n = f 0
  edge : ∀ i < n, G.Link s (f i) (f (i+1))
  minimal : ∀ m, G.OddClosed s m → n ≤ m

namespace OddRing

theorem seg (h : G.OddRing s n f) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    G.Walk s (f a) (f b) (b-a) := by
  refine ⟨fun i => f (a+i),by simp,by simp [Nat.add_sub_of_le hab],?_⟩
  exact fun i hi => h.edge (a+i) (by omega)

theorem short (h : G.OddRing s n f) (hij : i < j) (hj : j < n)
    (him : k < j-i) (hjm : k < n-j+i) : ¬G.Walk s (f i) (f j) k := by
  intro p
  have q := h.seg i j hij.le hj.le
  have r := h.seg j n hj.le le_rfl
  rw [h.close] at r
  have t := h.seg 0 i (Nat.zero_le _) (by omega)
  have e := h.odd
  by_cases he : (j-i+k)%2=1
  · have := h.minimal _ ⟨he,_,q.append p.reverse⟩
    omega
  have hu := (r.append t).append p
  have := h.minimal _ ⟨show (n-j+(i-0)+k)%2=1 by omega,_,hu⟩
  omega

theorem distinct (h : G.OddRing s n f) (hij : i < j) (hj : j < n) : f i ≠ f j := by
  intro e
  apply h.short (k:=0) hij hj (by omega) (by omega)
  rw [e]
  exact walk_zero _ _ _

theorem no_chord (h : G.OddRing s n f) (hij : i+1 < j) (hj : j < n)
    (hw : j+1 < n+i) : ¬G.Adj (f i) (f j) :=
  fun e => h.short (k:=1) (by omega) hj (by omega) (by omega)
    (Link.walk ⟨(h.edge i (by omega)).left,(h.edge j hj).left,e⟩)

theorem closing (h : G.OddRing s n f) (hi : i+1 = n) :
    G.Link s (f i) (f 0) := by
  have p := h.edge i (by omega)
  rwa [hi,h.close] at p

theorem lower (h : G.OddRing s n f) (ht : G.TriangleFree s) : 5 ≤ n := by
  have he := h.odd
  by_contra! hn
  have : n = 1 ∨ n = 3 := by omega
  rcases this with rfl|rfl
  · exact (h.closing (i:=0) rfl).ne rfl
  exact ht (h.edge 0 (by decide)) (h.edge 1 (by decide)) (h.closing (i:=2) rfl)

variable [LinearOrder V]

theorem upper (h : G.OddRing s n f) (hr : G.Rank s k) : n ≤ 2*k+1 := by
  by_contra! hn
  let a : Fin (k+1) → V := fun i => f (2*i.val)
  let b : Fin (k+1) → V := fun i => f (2*i.val+1)
  have hd {p q : ℕ} (hp : p < n) (hq : q < n) (e : f p = f q) : p = q := by
    rcases lt_trichotomy p q with l|l|l
    · exact (h.distinct l hq e).elim
    · exact l
    exact (h.distinct l hp e.symm).elim
  have ha : Function.Injective a := by
    intro x y e
    have := hd (p:=2*x.val) (q:=2*y.val) (by omega) (by omega) e
    omega
  have hb : Function.Injective b := by
    intro x y e
    have := hd (p:=2*x.val+1) (q:=2*y.val+1) (by omega) (by omega) e
    omega
  have hab (x y) : a x ≠ b y := by
    intro e
    have := hd (p:=2*x.val) (q:=2*y.val+1) (by omega) (by omega) e
    omega
  have hu := hr.packing (I:=univ) ha hb hab (fun i _ => h.edge (2*i.val) (by omega))
  simp at hu

end OddRing

variable [LinearOrder V]

theorem Rank.cover_or_ring (h : G.Rank s k) (ht : G.TriangleFree s) :
    (∃ t : Finset V, t.card=k ∧ G.Basis s t) ∨
    ∃ n f, G.OddRing s n f ∧ 5 ≤ n ∧ n ≤ 2*k+1 := by
  rcases odd_or_coloured G s with hn|⟨c,hc⟩
  · right
    obtain ⟨ho,x,f,hx,hy,he⟩ := Nat.find_spec hn
    have hring : G.OddRing s (Nat.find hn) f :=
      ⟨ho,hy.trans hx.symm,he,fun _ => Nat.find_min' hn⟩
    exact ⟨_,_,hring,hring.lower ht,hring.upper h⟩
  exact Or.inl (h.cover_of_colour hc)

end Net

end CommonGraphs

end
end CommutingLifts
