import CutOverlaps.Witnesses
import CutOverlaps.Dyadic

/-! From the two endpoint comparisons to a first return. The
external comparison theorem is stated as a section bound at that
return, for the concrete list of alternative targets in the guard
arrangement. No probability bound on ambiguity is assumed. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps

def firstReturn (R : ℕ → Prop) (L : ℕ) := R L ∧ ∀ u, 0 < u → u < L → ¬ R u

theorem exists_firstReturn {R : ℕ → Prop} {k : ℕ} (hk : 0 < k)
    (early : ¬ R 1) (late : R k) :
    ∃ t ∈ Finset.range (k-1), firstReturn R (t+2) := by
  have found : ∃ u, 0 < u ∧ R u := ⟨k,hk,late⟩
  let u := Nat.find found
  have pos : 0 < u := (Nat.find_spec found).1
  have le : u ≤ k := Nat.find_min' found ⟨hk,late⟩
  have ne : u ≠ 1 := fun e => early (e ▸ (Nat.find_spec found).2)
  refine ⟨u-2,Finset.mem_range.mpr (by omega),?_⟩
  rw [show u-2+2 = u by omega]
  exact ⟨(Nat.find_spec found).2,fun m hm lt h => Nat.find_min found lt ⟨hm,h⟩⟩

variable {A α β : Type*}

def alternatives (n s l t : ℕ) (y : Path A) : Alternatives A n t :=
  fun i => block ((l+i.val)*s) n y

variable [MeasurableSpace A]

def rival (D : Set (Path A)) (X Y : Cells (Path A)) (x y : Path A) :=
  y ∈ D ∧ y ∈ Y.atPoint x ∧ y ∉ X.atPoint x

theorem exists_rival {D : Set (Path A)} {X Y : Cells (Path A)}
    {x : Path A} (h : x ∈ Cells.ambiguous D X Y) :
    ∃ y, rival D X Y x y := by
  obtain ⟨y,hy,ne⟩ := not_subset.mp h
  exact ⟨y,hy.1,hy.2,ne⟩

variable [Fintype α] [DecidableEq α]

structure Geometry (n a h K s k l : ℕ) (q : α → ℝ) (r : ℝ)
    (X : Path A → α) (V : Path A → β)
    (D : Set (Path A)) (U H : Cells (Path A)) where
  returns : Path A → Path A → ℕ → Prop
  tests : ReturnSections A α β n a K q r
  start : ∀ x y, rival D U H x y → ¬ returns x y 1
  finish : ∀ x y, rival D U H x y → returns x y (k-l)
  detects : ∀ x y, rival D U H x y → ∀ t < k-l-1, firstReturn (returns x y) (t+2) →
    shift ((l:ℤ)*s) x ∈ tests.accepts X V h t (alternatives n s l t y)

namespace Geometry

variable {n a h K s k l : ℕ} {q : α → ℝ} {r c : ℝ}
    {X : Path A → α} {V : Path A → β} {D G : Set (Path A)} {U H : Cells (Path A)}
    (g : Geometry n a h K s k l q r X V D U H)

theorem cover (hl : l < k) :
    g.tests.covers X V h ((l:ℤ)*s) (Finset.range (k-l-1)) (Cells.ambiguous D U H) := by
  intro x hx
  obtain ⟨y,hy⟩ := exists_rival hx
  obtain ⟨t,ht,first⟩ := exists_firstReturn (Nat.sub_pos_of_lt hl) (g.start x y hy)
    (g.finish x y hy)
  exact ⟨t,ht,_,g.detects x y hy t (Finset.mem_range.mp ht) first⟩

variable [Fintype A] [Nonempty A]

include g in
theorem bound (p : Process A) (hl : l < k) (hk : 8 ≤ K) (hn : 0 < n)
    (na : n = a*h) (hc : 0 ≤ c) (strong : rateEnough (Fintype.card A) h K c)
    (common : AllTests p.law (shift h) X V G q r c) :
    p.law.real (Cells.ambiguous D U H ∩ (shift ((l:ℤ)*s) ⁻¹' G)) ≤
      ambiguityBudget (Fintype.card A) n :=
  g.tests.probability X V p hk hn na hc strong common (g.cover hl)

end Geometry
end CutOverlaps
