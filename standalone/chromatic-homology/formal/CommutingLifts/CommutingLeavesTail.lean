module
public import CommutingLifts.CommutingLeavesCosyzygy

/-!
# One exceptional term in a finite exact tail
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Lattice

variable {R G : Type} [CommRing R] [Group G]
variable {A B C D E F : Lattice R G}

/-- Number the incoming terms starting at zero.
Here B 0 denotes the boundary group attached to the desired homology. -/
structure Tail (R G : Type) [CommRing R] [Group G] where
  B : ℕ → Lattice R G
  T : ℕ → Lattice R G
  seq (i : ℕ) : SES (B (i+1)) (T i) (B i)

namespace Tail

variable (t : Tail R G) [Fintype G]

/-- A sufficiently high weak boundary allows descent. In a bounded
complex the last boundary is zero. -/
def Bounded := ∀ i, ∃ k ≥ i, (t.B k).Weak

theorem weak_above (h : t.Bounded) (m : ℕ)
    (ht : ∀ i, m ≤ i → (t.T i).Weak) : (t.B m).Weak := by
  obtain ⟨n,hn,hb⟩ := h m
  induction n, hn using Nat.le_induction with
  | base => exact hb
  | succ i hi ih => exact ih ((t.seq i).weak_target hb (ht i hi))

theorem shift_steps (i q : ℕ) (h : Stable (t.B (i+q)) A)
    (ht : ∀ j, i ≤ j → j < i+q → (t.T j).Weak) :
    Stable (t.B i) (A.iterShift q) := by
  induction q generalizing i with
  | zero => exact h
  | succ q ih =>
    have h1 : Stable (t.B (i+1+q)) A := by rwa [show i+1+q = i+(q+1) by omega]
    have hp := ih (i+1) h1 (fun j hj hk => ht j (by omega) (by omega))
    exact (t.seq i).shift (A.iterShift q).resolution (ht i le_rfl (by omega))
      (cofree_weak _) hp

theorem one_exception (h : t.Bounded) (q : ℕ)
    (hw : ∀ i, i ≠ q → (t.T i).Weak) :
    Nonempty ((t.B 0).Defect ≃ₗ[R] (t.T q).tate q) := by
  have ht := t.weak_above h (q+1) (fun i hi => hw i (by omega))
  have hb : Stable (t.B (0+q)) (t.T q) := by
    rw [zero_add]
    exact (t.seq q).stable_target ht
  exact (t.shift_steps 0 q hb (fun j _ hj => hw j (by omega))).defect

theorem no_exception (h : t.Bounded) (hw : ∀ i, (t.T i).Weak) :
    Subsingleton ((t.B 0).Defect) :=
  norm_full_iff.mp (weak_norm (t.weak_above h 0 (fun i _ => hw i)))

end Tail

end Lattice

end CommutingLeaves

end
end CommutingLifts
