import ReflectedPins.TrimJoint

/-! From the original sampled path to the clipped cumulative coordinates at every prefix. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


def index (n : ℕ) (x : ℝ) := ⌈(n:ℝ)*x⌉₊

theorem index_le (n : ℕ) {x : ℝ} (h : x ∈ clock) : index n x ≤ n :=
  Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) h.2)

/-- Probes of M from both sides and of X from above suffice. -/
def Trace (p : ℕ) (q : ℝ) (X M : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (E : ℝ) (R : Rows n p q E),
    E ≤ ε*n ∧ R.Integral ∧ ∀ x ∈ clock,
      |R.M (index n x)-n*M x| ≤ ε*n ∧ n*X x ≤ R.X (index n x)+ε*n

namespace Sample

variable {n p : ℕ} {q s t E : ℝ} (P : Sample n p q s t E)

theorem count_bounds (j : ℕ) : P.rows.M j ≤ P.marks j ∧ P.marks j ≤ P.rows.M j+E := by
  let a := P.active.filter (fun i => i < j)
  let b := P.live.filter (fun i => i < j)
  have hb : b ⊆ a := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp h₁).1,h₂⟩
  have ha : a ⊆ b ∪ P.rejected := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    rcases le_or_gt (P.toll i) E with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h₁,h⟩,h₂⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h₁,h⟩)
  have hc : (a.card:ℝ) ≤ ((b.card+P.rejected.card:ℕ):ℝ) :=
    Nat.cast_le.mpr ((card_le_card ha).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  exact ⟨Nat.cast_le.mpr (card_le_card hb),hc.trans (add_le_add le_rfl P.reject_count)⟩

end Sample

def SampleTrace (p : ℕ) (q s t : ℝ) (X M : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (E : ℝ) (P : Sample n p q s t E),
    E ≤ ε*n ∧ ∀ x ∈ clock,
      |P.marks (index n x)-n*M x| ≤ ε*n ∧ n*X x ≤ P.space (index n x)+ε*n

theorem SampleTrace.trace {p : ℕ} {q s t : ℝ} {X M : ℝ → ℝ}
    (H : SampleTrace p q s t X M) : Trace p q X M := by
  intro ε he
  obtain ⟨n,E,P,hE,h⟩ := H (ε/5) (by positivity)
  refine ⟨n,5*E,P.rows,by linarith only [hE],P.integral,?_⟩
  intro x hx
  obtain ⟨ha,hb⟩ := h x hx
  obtain ⟨hc,hd⟩ := P.count_bounds (index n x)
  have hw := P.space_bound (index_le n hx)
  exact ⟨abs_le.mpr ⟨by linarith only [(abs_le.mp ha).1,hE,P.pos,hd],
    by linarith only [(abs_le.mp ha).2,hE,P.pos,hc]⟩,by linarith only [hb,hE,P.pos,hw]⟩

end ReflectedPins
