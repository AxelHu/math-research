module

public import PriceWeyr.Probe
public import PriceWeyr.Blocks

/-!
# From concrete permutation counts to primary counts

For two endomorphisms on the same binary space the paired-row probes
recover kernel dimensions through half the shifted order. The only
link needed to a block presentation is the elementary-divisor formula
for those dimensions.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Probe

open Polynomial Binary

universe u
variable {V : Type u} [AddCommGroup V] [Module Bit V]
variable {A B : Module.End Bit V} {h : ℕ}

/-- The probes are a subset of all permutation tests. Each order 2n+1
up to h+1 is available. -/
def Same (h : ℕ) (A B : Module.End Bit V) : Prop :=
  ∀ n, 2 * n ≤ h → ∀ σ : Wiring n, count A σ = count B σ

def nullity (A : Module.End Bit V) (P : Bit[X]) : ℕ :=
  Module.finrank Bit (LinearMap.ker (aeval A P))

theorem kerSize_eq [Finite V] (A : Module.End Bit V) (P : Bit[X]) :
    kerSize A P = 2 ^ nullity A P := by
  change Nat.card (LinearMap.ker (aeval A P)) = _
  rw [Module.natCard_eq_pow_finrank (K := Bit), Nat.card_zmod]
  rfl

theorem Same.nullity_eq [Finite V] (s : Same h A B) (P : Bit[X])
    (hP : 0 < P.natDegree) (hd : P.natDegree ≤ h/2) (h1 : P.eval 1 = 1) :
    nullity A P = nullity B P := by
  obtain ⟨σ,hσ⟩ := read.{u} hP P le_rfl h1
  have he := s _ (by omega : 2 * P.natDegree ≤ h) σ
  rw [hσ V A, hσ V B, kerSize_eq, kerSize_eq] at he
  exact Nat.pow_right_injective (le_refl 2) (Nat.mul_left_cancel (pow_pos Nat.card_pos 2) he)

/-- The standard primary-kernel relation, required only at positive
exponents. For block arrays the right side is explicit by Blocks.count. -/
def Presents (A : Module.End Bit V) (z : (Label × ℕ) →₀ ℤ) : Prop :=
  (Module.finrank Bit V : ℝ) = pair (degree (weights deg)) z ∧
    ∀ q : Label, ∀ j : ℕ, 0 < j →
      (nullity A (q.val ^ j) : ℤ) = (deg q : ℤ) * cumulative z q j

theorem Same.necessary [Finite V] (s : Same h A B) {z z' : (Label × ℕ) →₀ ℤ}
    (ha : Presents A z) (hb : Presents B z') : agree deg (h / 2) z z' := by
  refine ⟨ha.1.symm.trans hb.1, ?_⟩
  intro q j hj
  rcases Nat.eq_zero_or_pos j with rfl|hp
  · simp [cumulative]
  have hd : (q.val ^ j).natDegree = j * deg q := natDegree_pow _ _
  have he := s.nullity_eq (q.val ^ j) (hd.symm ▸ Nat.mul_pos hp (positive q))
    (hd.trans_le hj) (label_eval q j)
  rw [← ha.2 q j hp, ← hb.2 q j hp, he]

theorem Same.recover [Finite V] (s : Same h A B) {x y : Blocks.Family Label}
    (ha : Presents A (Blocks.heights x)) (hb : Presents B (Blocks.heights y))
    (large : 2 * Module.finrank Bit V ≤ h) : x = y := by
  let obs (k : ℕ) (u v : Blocks.Family Label) :=
    agree deg (k / 2) (Blocks.heights u) (Blocks.heights v)
  have t : Tests Blocks.heights deg obs := by
    refine ⟨Blocks.columns, positive, labels, fun h => h, ?_⟩
    intro k u v huv
    exact ⟨huv.1, fun q j hj => huv.2 q j (by omega)⟩
  refine Blocks.injective (t.exact (h := h) (s.necessary ha hb) ?_)
  rw [← ha.1]
  exact_mod_cast large

end PhasePrices.Weyr.Probe
