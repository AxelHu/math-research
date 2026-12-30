module
public import CommutingLifts.CumulantsTop

/-!
# Intersection families with a rank bound and a weak order
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Chains

/-- A bounded-height meet family with closure, covering all partitions
of graphic rank less than d by proper elements. No realization is given. -/
structure Flats (s d : ℕ) (P : Type*) [SemilatticeInf P] [OrderTop P] where
  label : P → Part s
  close : Part s → P
  gc : GaloisConnection close label
  fixed : ∀ p, close (label p) = p
  cover : ∀ p, s+1 < blocks p + d → close p ≠ ⊤
  rank : P → ℕ
  strict : StrictMono rank
  bound : ∀ p, rank p ≤ d

namespace Flats

variable {s d : ℕ} {P Q : Type*} [SemilatticeInf P] [OrderTop P]
  [SemilatticeInf Q] [OrderTop Q]
  (F : Flats s d P) (G : Flats s d Q)

theorem top : F.label ⊤ = ⊤ := F.gc.u_top

theorem meet (a b : P) : F.label (a ⊓ b) = F.label a ⊓ F.label b :=
  F.gc.u_inf

theorem large (p : Part s) (h : F.close p = ⊤) : blocks p + d ≤ s+1 :=
  le_of_not_gt fun hh => F.cover p hh h

theorem closes_top : F.close ⊤ = ⊤ := by
  rw [← F.fixed ⊤, F.top]

theorem length_bound (l : List P) (hl : l.Pairwise (· < ·))
    (k : ℕ) (hk : ∀ a ∈ l, k ≤ F.rank a) : l.length + k ≤ d+1 ∨ l = [] := by
  induction l generalizing k with
  | nil => exact .inr rfl
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hl
    have h₁ : k ≤ F.rank a := hk a List.mem_cons_self
    have h₂ := F.bound a
    have hh := ih ht (k+1) (by
      intro b hb
      have := F.strict (ha b hb)
      omega)
    left
    rcases hh with hh | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega

include F in
theorem chains_end {l : List P} {n : ℕ} (h : Good n l) : n ≤ d+1 := by
  have hb := (F.length_bound l h.2.1 0 fun _ _ => Nat.zero_le _).resolve_right h.nonempty
  rwa [h.1, add_zero] at hb

/-- The spanning family of G is contained in that of F. -/
def Stronger : Prop := ∀ p, G.close p = ⊤ → F.close p = ⊤

def project : P → Q := fun a => G.close (F.label a)

theorem grows (a : P) : F.label a ≤ G.label (F.project G a) :=
  G.gc.le_u_l _

theorem monotone_project : Monotone (F.project G) :=
  G.gc.monotone_l.comp F.gc.monotone_u

theorem project_top : F.project G ⊤ = ⊤ := by
  rw [project, F.top, G.closes_top]

theorem proper (h : F.Stronger G) (a : P) : F.project G a = ⊤ ↔ a = ⊤ := by
  refine ⟨fun ha => ?_, fun ha => ha ▸ F.project_top G⟩
  exact (F.fixed a).symm.trans (h _ ha)

end Flats

end MatroidTests

end
end CommutingLifts
