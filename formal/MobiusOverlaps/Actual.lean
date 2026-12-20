import MobiusOverlaps.Cost

/-! Concrete fibres indexed by the actual restriction range. Each
ambient map occurs exactly once, regardless of word collisions. -/

noncomputable section
open Set
open scoped Classical
namespace MobiusOverlaps.Small

variable {A X Y : Type*} [Finite A] {N : ℕ}

def bucket (full : A → X) (base : A → Y) (y : Y) :=
  ((Set.toFinite {w | base w = y}).image full).toFinset

theorem mem_bucket {full : A → X} {base : A → Y} {x : X} {y : Y} :
    x ∈ bucket full base y ↔ ∃ w, base w = y ∧ full w = x := by
  rw [bucket,Set.Finite.mem_toFinset]
  rfl

def ofWords (full : A → X) (res : X → Y) (p : X → ℝ) (pos : ∀ w, 0 < p (full w))
    (bound : ∀ y, (full '' {w | (res ∘ full) w = y}).ncard ≤ N) :
    Fibres X (range (res ∘ full)) N where
  maps y := bucket full (res ∘ full) y.val
  p := p
  ne y := by
    obtain ⟨w,e⟩ := y.property
    exact ⟨full w,mem_bucket.mpr ⟨w,e,rfl⟩⟩
  positive y x hx := by
    obtain ⟨w,_,rfl⟩ := mem_bucket.mp hx
    exact pos w
  size y := by
    have h := bound y.val
    rw [Set.ncard_eq_toFinset_card _ ((Set.toFinite _).image full)] at h
    exact h

theorem unique_bucket (full : A → X) (res : X → Y) (x : range full) :
    ∃! y : range (res ∘ full), x.val ∈ bucket full (res ∘ full) y.val := by
  obtain ⟨w,hw⟩ := x.property
  refine ⟨⟨_,mem_range_self w⟩,mem_bucket.mpr ⟨w,rfl,hw⟩,?_⟩
  intro y hy
  obtain ⟨v,e,hv⟩ := mem_bucket.mp hy
  apply Subtype.ext
  exact e.symm.trans (congrArg res (hv.trans hw.symm))

end MobiusOverlaps.Small
