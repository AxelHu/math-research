import AnalyticOverlaps.Multiplicity

/-! Counting distinct regular inverse branches in an invariant region. -/

noncomputable section
namespace AnalyticOverlaps

open Function Finset

variable {X : Type*}

def BranchData.Regular (D : BranchData X) (n : ℕ) (y : X) : Prop :=
  ∀ x, D.f^[n] x = y → D.mult n x = 1

/-- The two-sheet condition at regular values is the only degree information
needed on the restricted map. -/
structure Region (D : BranchData X) where
  points : Set X
  infinite : points.Infinite
  maps : Set.MapsTo D.f points points
  two : ∀ y ∈ points, D.Regular 1 y →
    ∃ u ∈ points, ∃ v ∈ points, u ≠ v ∧ D.f u = y ∧ D.f v = y

namespace Region

variable {D : BranchData X} (B : Region D)

theorem regular_exists (n : ℕ) : ∃ y ∈ B.points, D.Regular n y := by
  classical
  obtain ⟨y, hy, h⟩ := B.infinite.exists_notMem_finset ((D.critical n).image (D.f^[n]))
  refine ⟨y, hy, ?_⟩
  intro x he
  have hp := D.mult_pos n x
  have hne : ¬ 1 < D.mult n x := fun hc =>
    h (mem_image.mpr ⟨x, D.mem_critical.mpr hc, he⟩)
  omega

theorem outer_regular {n : ℕ} {y : X} (hs : Surjective D.f) (h : D.Regular (n+1) y) :
    D.Regular 1 y := by
  intro u hu
  obtain ⟨x, hx⟩ := hs.iterate n u
  have h1 : D.f^[n+1] x = y := by rw [iterate_succ_apply', hx]; exact hu
  have h2 := h x h1
  rw [D.mult_succ, hx] at h2
  have := Nat.le_mul_of_pos_left (D.e u) (D.mult_pos n x)
  rw [show 1 = 0+1 from rfl, D.mult_succ, D.mult_zero, iterate_zero_apply, one_mul]
  have := D.positive u
  omega

theorem inner_regular {n : ℕ} {y u : X} (h : D.Regular (n+1) y) (hu : D.f u = y) :
    D.Regular n u := by
  intro x hx
  have h1 : D.f^[n+1] x = y := by rw [iterate_succ_apply', hx, hu]
  have := h x h1
  have hle : D.mult n x ≤ D.mult (n+1) x := D.mult_mono x (Nat.le_succ n)
  have := D.mult_pos n x
  omega

open scoped Classical in
def inside (n : ℕ) (y : X) : Finset X := (D.fiber n y).filter (· ∈ B.points)

@[simp] theorem mem_inside {n : ℕ} {x y : X} :
    x ∈ B.inside n y ↔ D.f^[n] x = y ∧ x ∈ B.points := by
  classical
  simp [inside]

theorem count (hs : Surjective D.f) (n : ℕ) {y : X} (hy : y ∈ B.points)
    (hr : D.Regular n y) : 2^n ≤ (B.inside n y).card := by
  classical
  induction n generalizing y with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨y, B.mem_inside.mpr ⟨rfl, hy⟩⟩
  | succ n ih =>
    obtain ⟨u, hu, v, hv, huv, hu', hv'⟩ := B.two y hy (outer_regular hs hr)
    have hdis : Disjoint (B.inside n u) (B.inside n v) := by
      apply disjoint_left.mpr
      intro x hx hx'
      exact huv ((B.mem_inside.mp hx).1.symm.trans (B.mem_inside.mp hx').1)
    have hsub : B.inside n u ∪ B.inside n v ⊆ B.inside (n+1) y := by
      intro x hx
      rw [B.mem_inside, iterate_succ_apply']
      rcases mem_union.mp hx with h | h
      · obtain ⟨hxu, hb⟩ := B.mem_inside.mp h
        exact ⟨by rw [hxu, hu'], hb⟩
      · obtain ⟨hxv, hb⟩ := B.mem_inside.mp h
        exact ⟨by rw [hxv, hv'], hb⟩
    apply le_trans _ (card_le_card hsub)
    rw [card_union_of_disjoint hdis, pow_succ, mul_two]
    exact Nat.add_le_add (ih hu (inner_regular hr hu')) (ih hv (inner_regular hr hv'))

end Region
end AnalyticOverlaps
