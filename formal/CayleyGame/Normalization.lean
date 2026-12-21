import CayleyGame.Descent
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Normalizing a whole table of group elements

The target group is arbitrary. We assume only normal subgroups
indexed by players and compatible values on the original rows.
There are no hypotheses on transitivity, sections or freeness.
-/

noncomputable section

namespace CayleyGame

variable (D : Type*) [Group D] [Fintype D] {I X Q G : Type*} [Group G] [MulAction D X]

def rounds (X : Type*) [MulAction D X] (n : ℕ) : ℕ :=
  orbitCount D X * ∑ k ∈ Finset.range n, depth k

def exponent (X : Type*) [MulAction D X] (n : ℕ) := rounds D X n - 1

variable [Finite X] [Fintype I] {L : I → X → Q} {K : I → Subgroup G} [∀ i, (K i).Normal]

omit [Fintype D] in
lemma rounds_pos [Nonempty X] {n : ℕ} (hn : 0 < n) : 0 < rounds D X n := by
  letI : Nonempty (MulAction.orbitRel.Quotient D X) :=
    ⟨Quotient.mk _ (Classical.choice ‹Nonempty X›)⟩
  have ho : 0 < orbitCount D X := Nat.card_pos
  have hsum : 0 < ∑ k ∈ Finset.range n, depth k :=
    (depth_pos 0).trans_le (Finset.single_le_sum (f := depth)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn))
  exact Nat.mul_pos ho hsum

theorem descend (hL : Symmetries D L) {g : X → G} (hc : Compatible L K g)
    (k : ℕ) (hk : k ≤ Fintype.card I) :
    ∃ φ : X → G, Profile D g (rounds D X k) φ ∧ Compatible L K φ ∧
      ∀ x, Stable D (stage K (Fintype.card I - k)) φ x := by
  induction k with
  | zero =>
    refine ⟨g, by simpa [rounds] using profile_zero D g, hc, fun x u => ?_⟩
    apply QuotientGroup.eq.mpr
    apply (stage_mem K).mpr
    exact fun S hs => False.elim (Nat.not_lt_of_ge (Finset.card_le_univ S) hs)
  | succ k ih =>
    obtain ⟨φ, hp, hc', hs⟩ := ih (by omega)
    have h := one_stage D hL hp hc' (by omega : 0 < Fintype.card I - k) hs
    rw [show Fintype.card I - (Fintype.card I - k) = k by omega,
      show Fintype.card I - k - 1 = Fintype.card I - (k + 1) by omega] at h
    simpa only [rounds, Finset.sum_range_succ, Nat.mul_add] using h

/-- At each player every original question and every orbit has
constant image. The abelianization is the scaled trace with a
single, row-independent offset. -/
theorem normalize [Nonempty I] [Nonempty X] (hL : Symmetries D L)
    {g : X → G} (hc : Compatible L K g) :
    ∃ (φ : X → G) (c : Abelianization G), Compatible L K φ ∧
      (∀ i x, Stable D (K i) φ x) ∧
      ∀ x, Abelianization.of (φ x) =
        trace D g x ^ (Fintype.card D ^ exponent D X (Fintype.card I)) * c := by
  obtain ⟨φ, ⟨c, hp⟩, hc', hs⟩ := descend D hL hc _ le_rfl
  rw [Nat.sub_self] at hs
  refine ⟨φ, c, hc', ?_, ?_⟩
  · intro i x u
    have h := stage_le K (by simp : 0 < ({i} : Finset I).card)
    rw [joint_singleton] at h
    exact quotient_mono h (hs x u)
  · intro x
    have hn : 0 < rounds D X (Fintype.card I) := rounds_pos D Fintype.card_pos
    have he : rounds D X (Fintype.card I) = exponent D X (Fintype.card I) + 1 :=
      (Nat.sub_add_cancel hn).symm
    rw [hp, he, base]

end CayleyGame
