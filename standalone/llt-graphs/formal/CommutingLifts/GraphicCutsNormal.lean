module
public import CommutingLifts.GraphicCutsGraft

/-!
# A bijection between legal strings and normal laminar data in all sizes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

/-- The last label to remain is the distinguished root. -/
abbrev Labels : ℕ → Type
  | 0 => Unit
  | n+1 => Option (Labels n)

abbrev Orders : ℕ → Type
  | 0 => Unit
  | n+1 => ℕ × Orders n

@[instance_reducible] def allLabels : (n : ℕ) → Fintype (Labels n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => by
    letI := allLabels n
    exact inferInstanceAs (Fintype (Option (Labels n)))

def base : (n : ℕ) → Labels n
  | 0 => ()
  | n+1 => some (base n)

def Accepted : (n : ℕ) → Square (Labels n) → Orders n → Prop
  | 0, _, _ => True
  | n+1, L, u => legal L u.1 ∧ Accepted n (project L u.1) u.2

/-- Read off the singleton multiplicity at each successive restriction. -/
def Reads : (n : ℕ) → Square (Labels n) → Orders n → Prop
  | 0, B, _ => B () () = 0
  | n+1, B, u => (∃ a, Top B a u.1) ∧ Reads n (rest B) u.2

theorem zero_normal (L : Square Unit) : Normal (fun _ _ => 0) L := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ _ => le_rfl⟩, ?_, ?_⟩
  · intro i j
    simp [distance]
  · intro s hs f _ i j hij
    exact (Nat.not_le.mpr hs hij).elim

theorem eligible (n : ℕ) (L B : Square (Labels n)) (u : Orders n)
    (hl : Sym L) (t : Tree B) (b : Fits B L) (r : Reads n B u) : Accepted n L u := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨⟨a, h⟩, tail⟩ := r
    exact ⟨h.legal t b, ih _ _ _ (hl.project _) t.rest (h.fits t b) tail⟩

theorem exists_normal (n : ℕ) (L : Square (Labels n)) (u : Orders n)
    (hl : Sym L) (h : Accepted n L u) :
    ∃ B, Normal B L ∧ Reads n B u := by
  induction n with
  | zero => exact ⟨_, zero_normal L, rfl⟩
  | succ n ih =>
    let _ : Nonempty (Labels n) := ⟨base n⟩
    let _ := allLabels n
    obtain ⟨g, tail⟩ := h
    obtain ⟨D, nd, rd⟩ := ih _ _ (hl.project _) tail
    obtain ⟨B, nb, rfl, htop⟩ := lift hl g nd
    exact ⟨B, nb, htop, rd⟩

theorem unique_normal (n : ℕ) (L : Square (Labels n)) (u : Orders n)
    (hl : Sym L) (B C : Square (Labels n)) (b : Normal B L) (c : Normal C L)
    (g : Reads n B u) (h : Reads n C u) : B = C := by
  induction n with
  | zero =>
    funext i j
    cases i
    cases j
    exact Eq.trans g (Eq.symm h)
  | succ n ih =>
    obtain ⟨⟨a, e⟩, r⟩ := g
    obtain ⟨⟨a', e'⟩, r'⟩ := h
    exact e.unique e' b c hl
      (ih _ _ (hl.project _) _ _ (e.delete b hl) (e'.delete c hl) r r')

theorem normal_form (n : ℕ) (L : Square (Labels n)) (u : Orders n) (hl : Sym L) :
    Accepted n L u ↔ ∃! B, Normal B L ∧ Reads n B u := by
  constructor
  · intro h
    obtain ⟨B,b,g⟩ := exists_normal n L u hl h
    exact ⟨B, ⟨b,g⟩, fun C c => unique_normal n L u hl C B c.1 b c.2 g⟩
  · rintro ⟨B,⟨b,r⟩,_⟩
    exact eligible n L B u hl b.toTree b.fits r

theorem Top.index {V : Type*} {B : Square (Option V)} {a a' k k' : ℕ}
    (h : Top B a k) (g : Top B a' k') : k = k' := by
  obtain ⟨i,hi⟩ := h.witness
  obtain ⟨j,hj⟩ := g.witness
  have := h.upper j
  have := g.upper i
  have := h.height
  have := g.height
  omega

theorem reads_once (n : ℕ) (B : Square (Labels n)) (u v : Orders n)
    (g : Reads n B u) (h : Reads n B v) : u = v := by
  induction n with
  | zero => exact Subsingleton.elim (α := Unit) u v
  | succ n ih =>
    obtain ⟨⟨a,e⟩, r⟩ := g
    obtain ⟨⟨a',e'⟩, r'⟩ := h
    exact Prod.ext (e.index e') (ih _ _ _ r r')

theorem read (n : ℕ) (B : Square (Labels n)) (h : Tree B)
    (hr : B (base n) (base n) = 0) : ∃ u, Reads n B u := by
  induction n with
  | zero => exact ⟨(), hr⟩
  | succ n ih =>
    let _ : Nonempty (Labels n) := ⟨base n⟩
    let _ := allLabels n
    obtain ⟨u, ru⟩ := ih (rest B) h.rest hr
    obtain ⟨p, _, hp⟩ := exists_max_image univ
      (fun i : Labels n => B none (some i)) univ_nonempty
    refine ⟨(B none none - B none (some p), u), ⟨B none (some p), ?_,
      fun i => hp i (mem_univ i), p, rfl⟩, ru⟩
    exact (Nat.add_sub_of_le (h.left none (some p))).symm

end GraphicCuts

end
end CommutingLifts
