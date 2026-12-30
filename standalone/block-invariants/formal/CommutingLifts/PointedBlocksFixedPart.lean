module
public import CommutingLifts.PointedBlocksTorsion

/-!
# Coprime fixed summands and equality in the height bound
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PointedBlocks

open Finset
open scoped Classical

namespace Height

variable {D Γ : Type*} [AddCommGroup D] [Group Γ]

def fixed (a : Γ →* AddMonoid.End D) : AddSubgroup D where
  carrier := {x | ∀ g, a g x = x}
  zero_mem' := fun g => map_zero (a g)
  add_mem' := fun {x y} hx hy g => by rw [map_add, hx g, hy g]
  neg_mem' := fun {x} hx g => by rw [map_neg, hx g]

/-- A retraction of the underlying group onto a subgroup. -/
def Splits (P : AddSubgroup D) : Prop :=
  ∃ r : D →+ D, (∀ x, r x ∈ P) ∧ ∀ x ∈ P, r x = x

theorem average [Fintype Γ] [Fintype D] (a : Γ →* AddMonoid.End D)
    (h : Nat.Coprime (Fintype.card Γ) (Fintype.card D)) :
    Splits (fixed a) := by
  obtain ⟨b, c, hbc⟩ := Nat.Coprime.isCoprime h
  let r := AddMonoidHom.mk' (fun x : D => b • ∑ g, a g x)
    (fun x y => by simp only [map_add, sum_add_distrib, smul_add])
  refine ⟨r, fun x s => ?_, fun x hx => ?_⟩
  · change a s (b • ∑ g, a g x) = b • ∑ g, a g x
    rw [map_zsmul, map_sum]
    exact congrArg (fun z : D => b • z) (Fintype.sum_equiv (Equiv.mulLeft s)
      (fun g => a s (a g x)) (fun g => a g x) (fun g => by
        change a s (a g x) = a (s * g) x
        rw [map_mul]
        rfl))
  · change b • ∑ g, a g x = x
    have hx' : ∀ g, a g x = x := hx
    simp only [hx', sum_const, card_univ]
    have hz : Fintype.card D • x = 0 := card_nsmul_eq_zero
    simpa only [add_smul, mul_smul, natCast_zsmul, hz, smul_zero, add_zero,
      one_smul] using congrArg (fun t : ℤ => t • x) hbc

def torsion (p m : ℕ) (P : AddSubgroup D) : Set D :=
  {x | p • x = 0 ∧ ∃ y ∈ P, m • y = x}

def weight (p m : ℕ) (P : AddSubgroup D) : ℕ := (torsion p m P).ncard

theorem monotone (p m : ℕ) {P Q : AddSubgroup D} (h : P ≤ Q) :
    torsion p m P ⊆ torsion p m Q := by
  rintro x ⟨hx, y, hy, hxy⟩
  exact ⟨hx, y, h hy, hxy⟩

theorem weight_le [Finite D] (p m : ℕ) (P : AddSubgroup D) :
    weight p m P ≤ weight p m (⊤ : AddSubgroup D) :=
  Set.ncard_le_ncard (monotone p m le_top)

/-- The kernel of a retraction meeting the elements of order dividing p trivially
is zero, by descending the powers of p. -/
theorem detect {p m : ℕ} {r : D →+ D}
    (h : ∀ x, p • (m • x) = 0 → r (m • x) = 0 → m • x = 0)
    (n : ℕ) {x : D} (hx : p ^ n • (m • x) = 0) (hr : r (m • x) = 0) :
    m • x = 0 := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_nsmul] at hx
    apply h x _ hr
    rw [smul_comm]
    apply ih
    · rwa [smul_comm m]
    · rw [smul_comm m, map_nsmul, hr, smul_zero]

theorem maximal [Finite D] {P : AddSubgroup D} (hs : Splits P) {p m n : ℕ}
    (hk : ∀ x : D, p ^ n • x = 0) :
    weight p m P = weight p m (⊤ : AddSubgroup D) ↔ ∀ x : D, m • x ∈ P := by
  constructor
  · intro hw
    have eq := Set.eq_of_subset_of_ncard_le (monotone p m (le_top (a := P))) hw.ge
    obtain ⟨r, hr, hr'⟩ := hs
    have det (x : D) (hx : p • (m • x) = 0) (hz : r (m • x) = 0) : m • x = 0 := by
      have hm : m • x ∈ torsion p m P := eq.symm ▸ (show m • x ∈ torsion p m
        (⊤ : AddSubgroup D) from ⟨hx, x, trivial, rfl⟩)
      obtain ⟨y, hy, hyx⟩ := hm.2
      rw [hr' _ (hyx ▸ P.nsmul_mem hy m)] at hz
      exact hz
    intro x
    have he : r (m • (x - r x)) = 0 := by
      rw [map_nsmul, map_sub, hr' (r x) (hr x), sub_self, smul_zero]
    have hz := detect det n (hk _) he
    rw [smul_sub, sub_eq_zero] at hz
    rw [hz]
    exact P.nsmul_mem (hr x) m
  · intro h
    have eq : torsion p m P = torsion p m (⊤ : AddSubgroup D) := by
      apply Set.Subset.antisymm (monotone p m le_top)
      rintro x ⟨hx, y, _, rfl⟩
      obtain ⟨r, hr, hr'⟩ := hs
      exact ⟨hx, r y, hr y, by rw [← map_nsmul, hr' _ (h y)]⟩
    rw [weight, weight, eq]

end Height

end PointedBlocks

end
end CommutingLifts
