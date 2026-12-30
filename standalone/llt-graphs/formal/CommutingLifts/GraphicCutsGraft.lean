module
public import CommutingLifts.GraphicCutsDelete

/-!
# The componentwise minimal attachment and existence of a normal lift
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

variable {V : Type*} {D : Square V} {L : Square (Option V)} {a k : ℕ} {p : V}

/-- Attach k new edges where the path to p first reaches depth a. -/
def graft (D : Square V) (p : V) (a k : ℕ) : Square (Option V)
  | none, none => a + k
  | none, some i => min a (D p i)
  | some i, none => min a (D p i)
  | some i, some j => D i j

theorem graft_rest (D : Square V) (p : V) (a k : ℕ) : rest (graft D p a k) = D := rfl

theorem graft_tree (h : Tree D) (p : V) (a k : ℕ) : Tree (graft D p a k) := by
  constructor
  · rintro (_|i) (_|j) <;> try rfl
    exact h.symm i j
  · rintro (_|i) (_|j) (_|l) <;> simp only [graft]
    · omega
    · omega
    · omega
    · have := h.fork p j l
      omega
    · omega
    · have ef := h.fork i p l
      rw [h.symm i p] at ef
      omega
    · have ef := h.fork p j i
      rw [h.symm j i] at ef
      omega
    · exact h.fork i j l

/-- The maximum always has a witness because the fixed root remains. -/
structure Attach (D : Square V) (L : Square (Option V)) (p : V) (a k : ℕ) : Prop where
  chosen : D p p + k - L none (some p) = a
  upper : ∀ i, D i i + k - L none (some i) ≤ a

theorem choose_attach [Fintype V] [Nonempty V] (D : Square V) (L : Square (Option V)) (k : ℕ) :
    ∃ p a, Attach D L p a k := by
  obtain ⟨p, _, h⟩ := exists_max_image univ (fun i => D i i + k - L none (some i)) univ_nonempty
  exact ⟨p, _, rfl, fun i => h i (mem_univ i)⟩

namespace Attach

theorem depth (h : Attach D L p a k) (g : legal L k) : a ≤ D p p := by
  have := g p
  have := h.chosen
  omega

theorem top (h : Attach D L p a k) (g : legal L k) : Top (graft D p a k) a k :=
  ⟨rfl, fun _ => min_le_left _ _, p, min_eq_left (h.depth g)⟩

theorem touch (h : Attach D L p a k) (g : legal L k) (ha : 0 < a) :
    distance (graft D p a k) none (some p) = L none (some p) := by
  have := h.chosen
  simp only [distance, graft, min_eq_left (h.depth g)]
  omega

theorem bound (h : Attach D L p a k) (g : legal L k) (n : Normal D (project L k)) (i : V) :
    distance (graft D p a k) none (some i) ≤ L none (some i) := by
  simp only [distance, graft]
  have := h.upper i
  have := h.chosen
  have hp := g p
  have hi := g i
  have hh := (n.fits p i).trans (min_le_right _ _)
  have := n.toTree.add p i
  omega

theorem fits (h : Attach D L p a k) (g : legal L k) (hl : Sym L)
    (n : Normal D (project L k)) : Fits (graft D p a k) L := by
  rintro (_|i) (_|j)
  · simp only [distance, graft]
    omega
  · exact h.bound g n j
  · rw [(graft_tree n.toTree p a k).swap, hl (some i) none]
    exact h.bound g n i
  · exact (n.fits i j).trans (min_le_left _ _)

end Attach

/-- Replace a tight shortcut by a tight path via the new label. -/
theorem Top.expand {A : Square (Option V)}
    (h : Top A a k) (t : Tree A) (b : Fits A L)
    (n : Normal (rest A) (project L k))
    {s : ℕ} (hs : 0 < s) (f : Option V → Prop)
    (hf : ∀ i j, s ≤ A i j → distance A i j = L i j → (f i ↔ f j))
    (i j : V) (hij : s ≤ rest A i j) : f (some i) ↔ f (some j) := by
  refine n.linked s hs (fun q => f (some q)) ?_ i j hij
  intro u v huv he
  rcases le_total (rest L u v) (L none (some u) + L none (some v) - 2*k) with hw|hw
  · rw [project, min_eq_left hw] at he
    exact hf _ _ huv he
  · rw [project, min_eq_right hw] at he
    obtain ⟨eu,ev,hu,hv⟩ := h.shortcut t b he
    exact (hf none _ (huv.trans hu) eu).symm.trans (hf none _ (huv.trans hv) ev)

theorem Attach.normal (h : Attach D L p a k) (g : legal L k) (hl : Sym L)
    (n : Normal D (project L k)) : Normal (graft D p a k) L := by
  have t := graft_tree n.toTree p a k
  have b := h.fits g hl n
  refine ⟨t, b, ?_⟩
  intro s hs f hf
  have old := (h.top g).expand t b n hs f hf
  have edge (q : V) (hq : s ≤ min a (D p q)) : f none ↔ f (some q) := by
    have ha := le_trans hq (min_le_left _ _)
    have hp : s ≤ graft D p a k none (some p) := by
      simpa only [graft, min_eq_left (h.depth g)] using ha
    exact (hf none _ hp (h.touch g (hs.trans_le ha))).trans
      (old p q (le_trans hq (min_le_right _ _)))
  rintro (_|i) (_|j) hij
  · exact Iff.rfl
  · exact edge j hij
  · exact (edge i hij).symm
  · exact old i j hij

theorem lift [Fintype V] [Nonempty V] (hl : Sym L) (g : legal L k)
    (n : Normal D (project L k)) :
    ∃ A, Normal A L ∧ rest A = D ∧ ∃ a, Top A a k := by
  obtain ⟨p,a,h⟩ := choose_attach D L k
  exact ⟨graft D p a k, h.normal g hl n, rfl, a, h.top g⟩

end GraphicCuts

end
end CommutingLifts
