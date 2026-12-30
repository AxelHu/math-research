module
public import CommutingLifts.GraphicCutsNormal

/-!
# Tight directed distances, integral fibres and the width test
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

abbrev Bounds (V : Type*) := V → V → ℤ

variable {V : Type*}

structure Tight (d : Bounds V) : Prop where
  diag : ∀ i, d i i = 0
  tri : ∀ i v j, d i j ≤ d i v + d v j

def width (d : Bounds V) : Square V := fun i j => (d i j + d j i).toNat

def slack (d : Bounds V) (i v j : V) : ℤ := d i v + d v j - d i j

def center (d : Bounds V) (c : V → ℤ) : Prop := ∀ i j, d i j - d j i = c j - c i

def feasible (d : Bounds V) (x : V → ℤ) : Prop :=
  ∀ i j, x j - x i ≤ d i j

def fold (d : Bounds (Option V)) (k : ℕ) : Bounds V :=
  fun i j => min (d (some i) (some j)) (d (some i) none + d none (some j) - k)

theorem Tight.width_eq {d : Bounds V} (h : Tight d) (i j : V) :
    (width d i j : ℤ) = d i j + d j i := by
  have := h.tri i j i
  have := h.diag i
  unfold width
  omega

theorem Tight.range {d : Bounds V} (h : Tight d) (i v j : V) :
    0 ≤ slack d i v j ∧ slack d i v j ≤ width d v i ∧ slack d i v j ≤ width d v j := by
  rw [h.width_eq v i, h.width_eq v j]
  have := h.tri i v j
  have := h.tri v i j
  have := h.tri i j v
  unfold slack
  omega

theorem center_iff {d : Bounds V} (o : V) :
    (∃ c, center d c) ↔ ∀ i j, slack d i o j = slack d j o i := by
  constructor
  · rintro ⟨c, h⟩ i j
    have := h i j
    have := h i o
    have := h o j
    unfold slack
    omega
  · intro h
    refine ⟨fun i => d o i - d i o, ?_⟩
    intro i j
    dsimp only
    specialize h i j
    unfold slack at h
    omega

variable {d : Bounds (Option V)} {k : ℕ}

theorem Tight.fold (h : Tight d) (g : legal (width d) k) :
    Tight (fold d k) := by
  constructor
  · intro i
    have := g i
    have := h.width_eq none (some i)
    rw [GraphicCuts.fold, h.diag]
    omega
  · intro i v j
    have := g v
    have := h.width_eq none (some v)
    have := h.tri (some i) (some v) (some j)
    have := h.tri (some i) (some v) none
    have := h.tri none (some v) (some j)
    unfold GraphicCuts.fold
    omega

theorem center.fold {c : Option V → ℤ} (h : center d c) (k : ℕ) :
    center (fold d k) (fun i => c (some i)) := by
  intro i j
  dsimp only
  have := h (some i) (some j)
  have := h (some i) none
  have := h none (some j)
  unfold GraphicCuts.fold
  omega

/-- The feasible sequences of k+1 consecutive values in a fibre
are detected by the shortcut inequalities. -/
theorem fold_iff [Fintype V] [Nonempty V] (x : V → ℤ) :
    feasible (fold d k) x ↔ feasible (fun i j => d (some i) (some j)) x ∧
      ∃ b : ℤ, ∀ i, x i - b ≤ d none (some i) ∧ b + k - x i ≤ d (some i) none := by
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := exists_max_image univ (fun i => x i - d none (some i)) univ_nonempty
    refine ⟨fun i j => (h i j).trans (min_le_left _ _), x p - d none (some p), ?_⟩
    intro i
    have := hp i (mem_univ i)
    have := (h i p).trans (min_le_right _ _)
    omega
  · rintro ⟨h, b, hb⟩ i j
    refine le_min (h i j) ?_
    have := (hb i).2
    have := (hb j).1
    omega

theorem width_fold (h : Tight d) (g : legal (width d) k) (i j : V) :
    width (fold d k) i j ≤ project (width d) k i j ∧
    (width (fold d k) i j < project (width d) k i j ↔
      (slack d (some i) none (some j) < k ∧ (k : ℤ) < slack d (some j) none (some i)) ∨
      (slack d (some j) none (some i) < k ∧ (k : ℤ) < slack d (some i) none (some j))) := by
  have := (h.fold g).width_eq i j
  have := h.width_eq none (some i)
  have := h.width_eq none (some j)
  have := h.width_eq (some i) (some j)
  have := g i
  have := g j
  simp only [project, rest, fold, slack] at *
  omega

theorem center.width_fold {c : Option V → ℤ} (hc : center d c) (h : Tight d)
    (g : legal (width d) k) : width (GraphicCuts.fold d k) = project (width d) k := by
  funext i j
  obtain ⟨hw,he⟩ := GraphicCuts.width_fold h g i j
  have := (center_iff (d := d) none).mp ⟨c,hc⟩ (some i) (some j)
  omega

end GraphicCuts

end
end CommutingLifts
