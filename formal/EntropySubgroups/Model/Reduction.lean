import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Real.Archimedean

/-!
# Finite models of finitely generated abelian groups

We reduce the free coordinates modulo a large prime and keep the finite
factor. An element of a subgroup of order below the prime has zero
residue in every free coordinate. For differences in the chosen finite
list this forces the original integer coordinates to vanish as well.
-/

noncomputable section

open Finset

namespace EntropySubgroups.Model

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {T : Type} [AddCommGroup T]

private def reduce (p : ℕ) : ((Fin n →₀ ℤ) × T) →+ ((Fin n → ZMod p) × T) :=
  AddMonoidHom.mk' (fun x => (fun a => (x.1 a : ZMod p), x.2)) (by
    intro x y
    apply Prod.ext
    · funext a
      change ((x.1 + y.1) a : ZMod p) = (x.1 a : ZMod p) + (y.1 a : ZMod p)
      rw [Finsupp.add_apply, Int.cast_add]
    · rfl)

private def restore (p : ℕ) : ((Fin n → ZMod p) × T) →+ ((Fin n →₀ ℤ) × T) :=
  (AddMonoidHom.inr _ _).comp (AddMonoidHom.snd _ _)

/-- The cutoff can exceed a prescribed real number independently of the
finite list on which equality of residues must imply equality. -/
private theorem choose_prime (X : Ω → (Fin n →₀ ℤ) × T) (c : ℝ) :
    ∃ p : ℕ, Nat.Prime p ∧ c < p ∧
      ∀ i j, (reduce p (X i)).1 = (reduce p (X j)).1 → (X i).1 = (X j).1 := by
  let D := fun a : Ω × Ω × Fin n => ((X a.1).1 a.2.2 - (X a.2.1).1 a.2.2).natAbs
  obtain ⟨m, hm⟩ := exists_nat_gt c
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (max m (univ.sup D + 1))
  refine ⟨p, hp, hm.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hlarge)), ?_⟩
  intro i j hij
  apply Finsupp.ext
  intro a
  have hlt : D (i, j, a) < p :=
    lt_of_le_of_lt (le_sup (mem_univ _))
      ((Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans hlarge))
  have he : ((X i).1 a : ZMod p) = ((X j).1 a : ZMod p) := congrFun hij a
  have hdiv : (p : ℤ) ∣ (X i).1 a - (X j).1 a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, he, sub_self]
  exact Int.sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
    (by rw [Int.natAbs_natCast]; exact hlt))

private theorem small_free_zero [Finite T] {p : ℕ} [Fact p.Prime]
    (V : AddSubgroup ((Fin n → ZMod p) × T)) (hv : Nat.card V < p)
    {x : (Fin n → ZMod p) × T} (hx : x ∈ V) : x.1 = 0 := by
  have hm : (Nat.card V : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt Nat.card_pos hv
  have he : Nat.card V • x = 0 := by
    simpa only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] using
      congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x, hx⟩ : V)))
  funext a
  have h : Nat.card V • x.1 a = 0 :=
    congrArg (fun z : (Fin n → ZMod p) × T => z.1 a) he
  rw [nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hm

/-- The group of the model lives in the bottom universe, independently
of the universe of the original group or of the finite list. -/
theorem reduce_on {H : Type*} [AddCommGroup H] [AddGroup.FG H]
    (X : Ω → H) (c : ℝ) :
    ∃ (B : Type) (_group : AddCommGroup B) (_finite : Fintype B)
      (ρ : H →+ B) (σ : B →+ H) (p : ℕ), c < p ∧
      (∀ i j, ρ (X i) = ρ (X j) ↔ X i = X j) ∧
      ∀ V : AddSubgroup B, Nat.card V < p → ∀ i j, ρ (X i) - ρ (X j) ∈ V →
        σ (ρ (X i) - ρ (X j)) = X i - X j := by
  classical
  obtain ⟨r, ι, hι, q, hq, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod H
  let T := DirectSum ι (fun a => ZMod (q a ^ e a))
  haveI : ∀ a, NeZero (q a ^ e a) := fun a => ⟨pow_ne_zero _ (hq a).ne_zero⟩
  haveI : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  letI : Fintype T := Fintype.ofFinite T
  obtain ⟨p, hp, hc, hfree⟩ := choose_prime (fun i => f (X i)) c
  letI : Fact p.Prime := ⟨hp⟩
  let B := (Fin r → ZMod p) × T
  let ρ : H →+ B := (reduce p).comp f.toAddMonoidHom
  let σ : B →+ H := f.symm.toAddMonoidHom.comp (restore p)
  refine ⟨B, inferInstance, inferInstance, ρ, σ, p, hc, ?_, ?_⟩
  · intro i j
    refine ⟨fun he => f.injective ?_, congrArg ρ⟩
    exact Prod.ext (hfree i j (congrArg Prod.fst he)) (congrArg (fun z : B => z.2) he)
  · intro V hv i j hij
    have hz : (ρ (X i)).1 = (ρ (X j)).1 :=
      sub_eq_zero.mp (small_free_zero V hv hij)
    have he := hfree i j hz
    have hr : restore p (ρ (X i) - ρ (X j)) = f (X i) - f (X j) := by
      apply Prod.ext
      · exact (sub_eq_zero.mpr he).symm
      · rfl
    change f.symm (restore p (ρ (X i) - ρ (X j))) = _
    rw [hr, ← map_sub, f.symm_apply_apply]

end EntropySubgroups.Model
