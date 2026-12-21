import PhaseDetection.GlueAssembly
import PhaseDetection.GluePowers
import PhaseDetection.MixingFamily

/-!
# Reconstructing a family of coefficients from bounded-order tests

The two-block bound applies to complex values and all odd powers.
The three-block bound applies to absolute values and all positive
powers. No finiteness or linear independence of the family is needed.
-/

namespace PhaseDetection.Glue

variable {p : ℕ} [Fact p.Prime] {V J A : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable [Fintype V] {L : J → V →ₗ[ZMod p] ZMod p} {ψ : AddChar (ZMod p) ℂ}
variable {Q R : QuadraticForm (ZMod p) V} {n d : ℕ}

/-- Agreement on both permutation families, through a specified order. -/
def Agree {B : Type*} (L : J → V →ₗ[ZMod p] ZMod p) (ψ : AddChar (ZMod p) ℂ)
    (Q R : QuadraticForm (ZMod p) V) (bound : ℕ) (observe : ℂ → B) : Prop :=
  ∀ k ≤ bound, ∀ π τ : J → Equiv.Perm (Fin k),
    observe (moment L Q π τ ψ 1) = observe (moment L R π τ ψ 1)

omit [Fintype V] in
private theorem odd_char (hodd : Odd p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  obtain ⟨v, hv⟩ := hodd
  omega

/-- Complex moments raised to an odd power recover a common square scale. -/
theorem family_of_odd (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (hψ : ψ.IsPrimitive)
    (f : A → QuadraticForm (ZMod p) V → ZMod p) (hf : ∀ i, Available L n (f i))
    (hd : Odd d) (agree : Agree L ψ Q R (2*n + rows p) (· ^ d)) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∀ i, f i R = u^2 * f i Q := by
  apply (Mixing.quadraticChar_family_iff (odd_char hodd) (fun i => f i Q) (fun i => f i R)).mp
  intro i j t
  obtain ⟨k, hk, ⟨P⟩⟩ := (hf i).mix (hf j) hinj hodd h t
  exact (P.odd_moment_iff (odd_char hodd) hψ Q R hd).mp (agree k (by omega) P.first P.second)

/-- With no grouping, the same two-block bound holds. -/
theorem family_of_complex (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (hψ : ψ.IsPrimitive)
    (f : A → QuadraticForm (ZMod p) V → ZMod p) (hf : ∀ i, Available L n (f i))
    (agree : Agree L ψ Q R (2*n + rows p) id) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∀ i, f i R = u^2 * f i Q := by
  apply family_of_odd hinj hodd h hψ f hf (show Odd 1 from odd_one)
  simpa only [Agree, pow_one, id_eq] using agree

/-- Absolute values recover a common nonzero scale. -/
theorem family_of_norm (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (hψ : ψ.IsPrimitive)
    (f : A → QuadraticForm (ZMod p) V → ZMod p) (hf : ∀ i, Available L n (f i))
    (agree : Agree L ψ Q R (3*n + 2*rows p) (‖·‖)) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∀ i, f i R = u * f i Q := by
  apply (Mixing.zero_family_iff (fun i => f i Q) (fun i => f i R)).mp
  intro i j s t
  obtain ⟨k, hk, ⟨P⟩⟩ := (hf i).mix_three (hf j) hinj hodd h s t
  exact (P.norm_moment_iff (odd_char hodd) hψ Q R).mp (agree k (by omega) P.first P.second)

/-- The same necessary condition holds for every positive power. -/
theorem family_of_power (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (hψ : ψ.IsPrimitive)
    (f : A → QuadraticForm (ZMod p) V → ZMod p) (hf : ∀ i, Available L n (f i))
    (hd : d ≠ 0) (agree : Agree L ψ Q R (3*n + 2*rows p) (· ^ d)) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∀ i, f i R = u * f i Q :=
  family_of_norm hinj hodd h hψ f hf
    (fun k hk π τ => norm_eq_of_pow_eq hd (agree k hk π τ))

end PhaseDetection.Glue
