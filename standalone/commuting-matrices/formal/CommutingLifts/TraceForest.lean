module
public import CommutingLifts.Cuts

/-!
# The trace identity on a forest
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix Tensor

namespace Network

variable {E V I K : Type*} [Field K] [Fintype I]

variable [CharP K 2]

lemma of_bracket {A X : Matrix I I K} (h : bracket A X = 0) : Commute A X := by
  change A * X = X * A
  apply Matrix.ext
  intro i j
  apply CharTwo.add_eq_zero.mp
  exact congrArg (fun M => M i j) h

variable [LinearOrder I]

lemma g_sum (A : Matrix I I K) (D : E → Matrix I I K)
    (h : ∀ i, Commute A (D i)) (U : Finset E) :
    g A (∑ i ∈ U, D i) = ∑ i ∈ U, g A (D i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,g_zero]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      g_add (h i) (Commute.sum_right S D A (fun j _ => h j)),ih]

variable [Fintype E] [DecidableEq V]

lemma g_push {s : E → V} {A : V → Matrix I I K} {D : E → Matrix I I K}
    (h : ∀ i, Commute (A (s i)) (D i)) (v : V) :
    Commute (A v) (push s D v) ∧
    g (A v) (push s D v) = push s (fun i => g (A (s i)) (D i)) v := by
  let W := fun i => if s i = v then D i else 0
  have hw (i : E) : Commute (A v) (W i) := by
    unfold W
    split
    · subst v; exact h i
    · exact Commute.zero_right _
  refine ⟨Commute.sum_right _ W _ (fun i _ => hw i), (g_sum _ W hw _).trans ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold W
  split
  · subst v; rfl
  · exact g_zero _

variable [Fintype V]

/-- The tensor identity kills any balanced assignment with zero double
commutator on each edge. This implication holds even in graphs with cycles. -/
theorem trace_of_flow_zero {s t : E → V} {A : V → Matrix I I K}
    (h : Compatible s t A) {Z : E → Matrix I I K} (hb : ∀ v, balance s t A Z v = 0)
    (hz : ∀ i, flow (A (s i)) (A (t i)) (Z i) = 0) :
    ∑ i, trace (defect (A (s i)) (A (t i)) * sqEntries (Z i)) = 0 := by
  let D := incident t A Z
  let E' := incident s A Z
  have hd (i : E) : Commute (A (s i)) (D i) := of_bracket (hz i)
  have he (i : E) : Commute (A (t i)) (E' i) :=
    of_bracket ((flow_flip (h i).symm _).trans (hz i))
  have hv (v : V) :
      push s (fun i => g (A (s i)) (D i)) v + push t (fun i => g (A (t i)) (E' i)) v = 0 := by
    obtain ⟨cd,ed⟩ := g_push hd v
    obtain ⟨ce,ee⟩ := g_push he v
    rw [← ed,← ee,← g_add cd ce]
    change g (A v) (balance s t A Z v) = 0
    rw [hb,g_zero]
  have hx := Finset.sum_eq_zero (s := Finset.univ) (fun v _ => hv v)
  rw [Finset.sum_add_distrib,sum_push,sum_push,← Finset.sum_add_distrib] at hx
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) hx
  rw [edge (h i),hz,q_zero_left,q_zero_right,add_zero,add_zero]
  rfl

theorem forest_trace {s t : E → V} (hc : Cuts s t) {A : V → Matrix I I K}
    (h : Compatible s t A) {Z : E → Matrix I I K} (hb : ∀ v, balance s t A Z v = 0) :
    ∑ i, trace (defect (A (s i)) (A (t i)) * sqEntries (Z i)) = 0 :=
  trace_of_flow_zero h hb (cuts_flow hc h hb)

end Network

end
end CommutingLifts
