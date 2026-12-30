module
public import CommutingLifts.GraphicCutsEnumeration

/-!
# Translation of the laminar zonotope and its behaviour at a deepest branch
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

variable {V : Type*}

/-- An edge of the rooted tree contributes one to the forward width
when it is on the path to j and not on the path to i. -/
def residual (d : Bounds V) (B : Square V) : Bounds V :=
  fun i j => d i j - B j j + B i j

def Packs (d : Bounds V) (B : Square V) := ∃ x, feasible (residual d B) x

theorem residual_sum {d : Bounds V} (hd : Tight d) {B : Square V} (h : Tree B) (i j : V) :
    residual d B i j + residual d B j i = (width d i j : ℤ) - distance B i j := by
  have := h.add i j
  rw [hd.width_eq]
  unfold residual
  rw [h.symm j i]
  omega

theorem Packs.fits {d : Bounds V} (hd : Tight d) {B : Square V} (h : Tree B)
    (p : Packs d B) : Fits B (width d) := by
  obtain ⟨x,hx⟩ := p
  intro i j
  have := residual_sum hd h i j
  have := hx i j
  have := hx j i
  omega

variable {d : Bounds (Option V)} {B L : Square (Option V)} {a k : ℕ}

theorem Top.pack_down (ht : Top B a k) (h : Tree B) (p : Packs d B) :
    Packs (fold d k) (rest B) := by
  obtain ⟨x,hx⟩ := p
  refine ⟨tailValues x, ?_⟩
  intro i j
  have g := h.fork (some i) none (some j)
  rw [h.symm (some i) none] at g
  have := ht.upper i
  have := ht.upper j
  have := ht.height
  have e := hx (some i) none
  have f := hx none (some j)
  have b := hx (some i) (some j)
  simp only [residual, fold, rest, tailValues, h.symm (some i) none] at e f b ⊢
  omega

/-- When the branching point lies on the path from i to j,
the residual of the shortcut is exactly the sum of its two legs. -/
theorem Top.pack_path (ht : Top B a k) (h : Tree B) {x : V → ℤ}
    (hx : feasible (residual (fold d k) (rest B)) x)
    {i j : V} (hp : B none (some i) + B none (some j) = a + rest B i j) :
    x j - x i ≤ residual d B (some i) none + residual d B none (some j) := by
  have := ht.height
  have b := hx i j
  simp only [residual, fold, rest, h.symm (some i) none] at hp b ⊢
  omega

/-- In a deepest branch the overlap of any two distinct remaining
labels is at most a. A tight neighbour p then anchors the new origin. -/
theorem Top.pack_at (ht : Top B a k) (h : Tree B) {x : V → ℤ}
    (hx : feasible (residual (fold d k) (rest B)) x)
    (deep : ∀ i j, i ≠ j → rest B i j ≤ a)
    (p : V) (hp : B none (some p) = a)
    (he : residual d B none (some p) + residual d B (some p) none = 0) :
    ∃ c : ℤ, ∀ i, x i - c ≤ residual d B none (some i) ∧
      c - x i ≤ residual d B (some i) none := by
  refine ⟨x p - residual d B none (some p),?_⟩
  intro i
  by_cases hi : p = i
  · subst i
    omega
  have g := h.mixed (some p) none (some i) (by
    rw [h.symm (some p) none, hp]
    exact deep p i hi)
  rw [h.symm (some p) none, hp, min_eq_right (ht.upper i)] at g
  have e : B none (some p) + B none (some i) = a + rest B p i := by rw [hp,rest,g]
  have f : B none (some i) + B none (some p) = a + rest B i p := by
    rw [h.rest.symm i p, add_comm (B none (some i))]
    exact e
  have := ht.pack_path h hx e
  have := ht.pack_path h hx f
  omega

theorem Top.pack_root [Fintype V] [Nonempty V] (ht : Top B a k) (h : Tree B)
    (hf : Fits B (width d)) (hd : Tight d) {x : V → ℤ}
    (hx : feasible (residual (fold d k) (rest B)) x)
    (deep : ∀ i j, i ≠ j → rest B i j ≤ a) (ha : a = 0) :
    ∃ c : ℤ, ∀ i, x i - c ≤ residual d B none (some i) ∧
      c - x i ≤ residual d B (some i) none := by
  have e : feasible (fold (residual d B) 0) x := by
    intro i j
    apply le_min
    · have b := hx i j
      simp only [residual, fold, rest] at b ⊢
      omega
    rw [Int.natCast_zero, sub_zero]
    by_cases hij : i = j
    · subst j
      have := residual_sum hd h none (some i)
      have := hf none (some i)
      omega
    exact ht.pack_path h hx (by have := deep i j hij; have := ht.upper i; have := ht.upper j; omega)
  simpa only [Int.natCast_zero,add_zero] using ((fold_iff x).mp e).2

theorem Top.pack_up [Fintype V] [Nonempty V] (ht : Top B a k)
    (h : Normal B L) (hs : Sym L) (hd : Tight d)
    (hw : ∀ i j, width d i j ≤ L i j) (hf : Fits B (width d))
    (deep : ∀ i j, i ≠ j → rest B i j ≤ a)
    (q : Packs (fold d k) (rest B)) : Packs d B := by
  obtain ⟨x,hx⟩ := q
  have f : ∃ c : ℤ, ∀ i, x i - c ≤ residual d B none (some i) ∧
      c - x i ≤ residual d B (some i) none := by
    by_cases ha : a = 0
    · exact ht.pack_root h.toTree hf hd hx deep ha
    obtain ⟨p,hp,ep⟩ := ht.tight h hs (Nat.pos_of_ne_zero ha)
    apply ht.pack_at h.toTree hx deep p hp
    rw [residual_sum hd h.toTree]
    have := hw none (some p)
    have := hf none (some p)
    omega
  obtain ⟨c,hc⟩ := f
  refine ⟨fun y => y.elim c x, ?_⟩
  rintro (_|i) (_|j)
  · simp [residual,hd.diag]
  · exact (hc j).1
  · exact (hc i).2
  · have b := hx i j
    simp only [Option.elim, residual, fold, rest] at b ⊢
    omega

end GraphicCuts

end
end CommutingLifts
